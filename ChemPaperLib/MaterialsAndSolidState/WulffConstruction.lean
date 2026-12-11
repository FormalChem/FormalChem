import ChemPaperLib.Thermodynamics.GibbsDuhem
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Wulff construction in three-dimensional Euclidean space

An orientation is an outward unit normal. In the equilibrium model the only energy is
the directional surface tension integrated against surface area in normal coordinates.
The support envelope can touch a defining plane along a face of any dimension.

The variational theorem uses two explicit inputs from convex geometry: Brunn–Minkowski
for the two bodies, and the first variation of volume under displacement of defining
planes. For a polytope the area measure puts the area of each facet at its outward
normal, so the integral is the usual sum of tension times facet area. The comparison
uses inclusion of the Minkowski sum in the displaced half-spaces and a right derivative.
For aligned orthorhombic boxes we prove the inequality directly from Lebesgue volume
and the six-atom facet area measure.
-/

namespace ChemPaperLib.MaterialsAndSolidState.WulffConstruction

noncomputable section

open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := sphere (0 : Space) 1

private instance : Nonempty Direction :=
  ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩

/-- Uniformly positive and bounded tension. No convexity of the polar plot is required. -/
structure ModelAssumptions (γ : Direction → ℝ) where
  innerRadius : ℝ
  outerRadius : ℝ
  positive : 0 < innerRadius
  lower : ∀ n, innerRadius ≤ γ n
  upper : ∀ n, γ n ≤ outerRadius

def wulff (f : Direction → ℝ) : Set Space := {x | ∀ n : Direction, ⟪x, (n : Space)⟫ ≤ f n}

def support (K : Set Space) (n : Direction) : ℝ :=
  sSup ((fun x : Space => ⟪x, (n : Space)⟫) '' K)

/-- Contact with the defining plane at its prescribed offset. -/
def contact (γ : Direction → ℝ) (n : Direction) : Set Space :=
  {x ∈ wulff γ | ⟪x, (n : Space)⟫ = γ n}

theorem wulff_eq_iInter (γ : Direction → ℝ) :
    wulff γ = ⋂ n : Direction, {x : Space | ⟪x, (n : Space)⟫ ≤ γ n} := by
  ext x
  simp [wulff]

theorem wulff_convex (γ : Direction → ℝ) : Convex ℝ (wulff γ) := by
  intro x hx y hy a b ha hb hab n
  simp only [inner_add_left, real_inner_smul_left]
  calc
    _ ≤ a * γ n + b * γ n := add_le_add (mul_le_mul_of_nonneg_left (hx n) ha)
      (mul_le_mul_of_nonneg_left (hy n) hb)
    _ = γ n := by rw [← add_mul, hab, one_mul]

private theorem inner_ball {f : Direction → ℝ} {r : ℝ} (hf : ∀ n, r ≤ f n) :
    closedBall 0 r ⊆ wulff f := by
  intro x hx n
  exact (real_inner_le_norm x n).trans (by
    rw [norm_eq_of_mem_sphere n, mul_one]
    exact (mem_closedBall_zero_iff.mp hx).trans (hf n))

private theorem outer_ball {f : Direction → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ n, f n ≤ R) :
    wulff f ⊆ closedBall 0 R := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases hz : x = 0
  · simpa [hz] using hR
  let n : Direction := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩
  have heq : ⟪x, (n : Space)⟫ = ‖x‖ := by
    change ⟪x, ‖x‖⁻¹ • x⟫ = _
    rw [real_inner_smul_self_right]
    field_simp
  exact heq ▸ (hx n).trans (hf n)

theorem wulff_ball_bounds {γ : Direction → ℝ} (M : ModelAssumptions γ) :
    closedBall 0 M.innerRadius ⊆ wulff γ ∧ wulff γ ⊆ closedBall 0 M.outerRadius :=
  ⟨inner_ball M.lower, outer_ball
    (M.positive.le.trans ((M.lower (Classical.arbitrary Direction)).trans (M.upper _))) M.upper⟩

private theorem compact_of_bound {f : Direction → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ n, f n ≤ R) :
    IsCompact (wulff f) := by
  apply (isCompact_closedBall (0 : Space) R).of_isClosed_subset _ (outer_ball hR hf)
  rw [wulff_eq_iInter]
  exact isClosed_iInter fun n => isClosed_le (by fun_prop) continuous_const

theorem wulff_isCompact {γ : Direction → ℝ} (M : ModelAssumptions γ) : IsCompact (wulff γ) :=
  compact_of_bound (M.positive.le.trans ((M.lower (Classical.arbitrary Direction)).trans
    (M.upper _))) M.upper

private theorem origin_mem {γ : Direction → ℝ} (M : ModelAssumptions γ) : 0 ∈ wulff γ := by
  intro n
  simpa using M.positive.le.trans (M.lower n)

private theorem inner_le_support {γ : Direction → ℝ} {x : Space} (hx : x ∈ wulff γ)
    (n : Direction) : ⟪x, (n : Space)⟫ ≤ support (wulff γ) n :=
  le_csSup ⟨γ n, by rintro _ ⟨y, hy, rfl⟩; exact hy n⟩ ⟨x, hx, rfl⟩

theorem support_le_energy {γ : Direction → ℝ} (M : ModelAssumptions γ) (n : Direction) :
    support (wulff γ) n ≤ γ n :=
  csSup_le (Set.Nonempty.image _ ⟨0, origin_mem M⟩) (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx n)

/-- The support plot cuts out the same crystal and dominates every compact body's
support plot lying below the prescribed tension. -/
theorem wulff_support_envelope {γ : Direction → ℝ} (M : ModelAssumptions γ) :
    wulff (support (wulff γ)) = wulff γ ∧
    ∀ K : Set Space, IsCompact K → K.Nonempty → support K ≤ γ → support K ≤ support (wulff γ) := by
  constructor
  · exact Subset.antisymm (fun _ hx n => (hx n).trans (support_le_energy M n))
      (fun _ hx n => inner_le_support hx n)
  · intro K hK hne hle n
    have hsub : K ⊆ wulff γ := by
      intro x hx m
      have hb := hK.bddAbove_image (f := fun y : Space => ⟪y, (m : Space)⟫) (by fun_prop)
      exact (le_csSup hb ⟨x, hx, rfl⟩).trans (hle m)
    apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact inner_le_support (hsub hx) n

theorem contact_iff_support_eq {γ : Direction → ℝ} (M : ModelAssumptions γ) (n : Direction) :
    (contact γ n).Nonempty ↔ support (wulff γ) n = γ n := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact (support_le_energy M n).antisymm (he ▸ inner_le_support hx n)
  · intro he
    let p := fun x : Space => ⟪x, (n : Space)⟫
    obtain ⟨x, hx, hmax⟩ := (wulff_isCompact M).exists_isMaxOn ⟨0, origin_mem M⟩
      (show ContinuousOn p _ from (by fun_prop : Continuous p).continuousOn)
    refine ⟨x, hx, (hx n).antisymm ?_⟩
    rw [← he]
    exact csSup_le (Set.Nonempty.image _ ⟨0, origin_mem M⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy)

/-- A planar facet has a relative interior point: a disk of positive radius in its
supporting plane lies inside the body. The center need not touch a prescribed plane
in the input plot. -/
def HasFacet (K : Set Space) (n : Direction) : Prop :=
  ∃ x ∈ K, ⟪x, (n : Space)⟫ = support K n ∧ ∃ ε > 0,
    ∀ v : Space, ⟪v, (n : Space)⟫ = 0 → ‖v‖ ≤ ε → x + v ∈ K

private theorem active_at_support {γ : Direction → ℝ} (hγ : Continuous γ)
    {x : Space} (hx : x ∈ wulff γ) {n : Direction} (hs : ⟪x, (n : Space)⟫ = support (wulff γ) n) :
    ∃ m : Direction, ⟪x, (m : Space)⟫ = γ m := by
  let gap := fun m : Direction => γ m - ⟪x, (m : Space)⟫
  have hg : Continuous gap := hγ.sub (continuous_const.inner continuous_subtype_val)
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  refine ⟨m, (hx m).antisymm ?_⟩
  by_contra! h
  have hd : 0 < gap m := sub_pos.mpr h
  have hmove : x + gap m • (n : Space) ∈ wulff γ := by
    intro u
    have hdot : ⟪(n : Space), (u : Space)⟫ ≤ 1 := by
      simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (n : Space) (u : Space)
    have hgap : gap m ≤ γ u - ⟪x, (u : Space)⟫ := hm (Set.mem_univ u)
    rw [inner_add_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hdot hd.le]
  have hh := inner_le_support hmove n
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, hs] at hh
  linarith

private theorem facet_contact {γ : Direction → ℝ} (M : ModelAssumptions γ) (hγ : Continuous γ)
    {n : Direction} (hf : HasFacet (wulff γ) n) : (contact γ n).Nonempty := by
  obtain ⟨x, hx, hs, ε, hε, hdisk⟩ := hf
  obtain ⟨m, hm⟩ := active_at_support hγ hx hs
  let c := ⟪(m : Space), (n : Space)⟫
  let v : Space := (m : Space) - c • (n : Space)
  have hv : ⟪v, (n : Space)⟫ = 0 := by
    simp [v, c, inner_sub_left, real_inner_smul_left, norm_eq_of_mem_sphere]
  have hv0 : v = 0 := by
    by_contra hne
    let u : Space := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hne
    have hstep := hdisk (ε • u)
      (by simp [u, real_inner_smul_left, hv]) (by simp [norm_smul, hu, abs_of_pos hε])
    have hstep' := hstep m
    rw [inner_add_left, real_inner_smul_left, hm] at hstep'
    have hid : (m : Space) = v + c • (n : Space) := by simp [v]
    have hdot : ⟪u, (m : Space)⟫ = ‖v‖ := by
      rw [show ⟪u, (m : Space)⟫ = ⟪u, v + c • (n : Space)⟫ from congrArg (inner ℝ u) hid]
      simp [u, inner_add_right, real_inner_smul_right, real_inner_smul_left, hv,
        pow_two, norm_ne_zero_iff.mpr hne]
    rw [hdot] at hstep'
    linarith [mul_pos hε (norm_pos_iff.mpr hne)]
  have hmn : (m : Space) = c • (n : Space) := sub_eq_zero.mp hv0
  have hc : |c| = 1 := by
    simpa [norm_smul, norm_eq_of_mem_sphere] using (congrArg norm hmn).symm
  have hxpos : 0 ≤ ⟪x, (n : Space)⟫ := by
    simpa [hs] using inner_le_support (origin_mem M) n
  have hcpos : 0 < c := by
    rw [hmn, real_inner_smul_right] at hm
    by_contra! h
    exact (M.positive.trans_le (M.lower m)).not_ge
      (hm ▸ mul_nonpos_of_nonpos_of_nonneg h hxpos)
  rw [abs_of_pos hcpos] at hc
  have hsame : m = n := Subtype.ext (by simpa [hc] using hmn)
  exact ⟨x, hx, hsame ▸ hm⟩

/-- A strict support gap excludes contact with the prescribed plane. For continuous
tension it also excludes an actual positive-area facet with that outward normal. -/
theorem inactive_orientation_absent {γ : Direction → ℝ} (M : ModelAssumptions γ) (n : Direction)
    (h : support (wulff γ) n < γ n) :
    contact γ n = ∅ ∧ (Continuous γ → ¬ HasFacet (wulff γ) n) := by
  have hn := mt (contact_iff_support_eq M n).mp h.ne
  exact ⟨Set.not_nonempty_iff_eq_empty.mp hn, fun hγ hf => hn (facet_contact M hγ hf)⟩

theorem wulff_scale (γ : Direction → ℝ) {a : ℝ} (ha : 0 < a) :
    wulff (fun n => a * γ n) = a • wulff γ := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨a⁻¹ • x, fun n => ?_, smul_inv_smul₀ ha.ne' x⟩
    rw [real_inner_smul_left, inv_mul_eq_div]
    exact (div_le_iff₀ ha).mpr ((hx n).trans_eq (mul_comm _ _))
  · rintro _ ⟨x, hx, rfl⟩ n
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hx n) ha.le

/-- The support distance of a dilated crystal divided by the tension is the dilation
factor at each planar facet of a crystal with continuous tension. -/
theorem facet_distance_ratio {γ : Direction → ℝ} (M : ModelAssumptions γ) {a : ℝ}
    (hγ : Continuous γ) (ha : 0 < a) {n : Direction} (hn : HasFacet (wulff γ) n) :
    support (a • wulff γ) n / γ n = a := by
  let Ma : ModelAssumptions (fun m => a * γ m) :=
    ⟨a * M.innerRadius, a * M.outerRadius, mul_pos ha M.positive,
      fun m => by gcongr; exact M.lower m, fun m => by gcongr; exact M.upper m⟩
  obtain ⟨x, hx, he⟩ := facet_contact M hγ hn
  have hc : (contact (fun m => a * γ m) n).Nonempty :=
    ⟨a • x, wulff_scale γ ha ▸ Set.smul_mem_smul_set hx, by rw [real_inner_smul_left, he]⟩
  rw [← wulff_scale γ ha, (contact_iff_support_eq Ma n).mp hc]
  exact mul_div_cancel_right₀ a (M.positive.trans_le (M.lower n)).ne'

theorem isotropic_wulff {r : ℝ} (hr : 0 ≤ r) :
    wulff (fun _ => r) = closedBall 0 r :=
  Subset.antisymm (outer_ball hr fun _ => le_rfl) (inner_ball fun _ => le_rfl)

/-- Lebesgue volume and total surface energy in normal coordinates. -/
def bodyVolume (K : Set Space) : ℝ := volume.real K

def surfaceEnergy (γ : Direction → ℝ) (area : Measure Direction) : ℝ := ∫ n, γ n ∂area

/-- The directional Aleksandrov first-variation formula for offsets `f` moved at speeds
`γ`. Only the derivative from positive times is needed, even when some planes coincide
with lower-dimensional faces. The measure is finite and the tension is integrable. -/
structure HasAreaVariation (f γ : Direction → ℝ) (area : Measure Direction) : Prop where
  finite : IsFiniteMeasure area
  integrable : Integrable γ area
  variation : HasDerivWithinAt (fun t => bodyVolume (wulff (fun n => f n + t * γ n)))
    (surfaceEnergy γ area) (Ioi 0) 0

/-- Three-dimensional Brunn–Minkowski for the pair `K,L`, with the nonnegative cube
roots of their volumes written as `a,b`. The comparison is between finite volumes
at positive separation parameters, without any assumption on derivatives or energy. -/
def BrunnMinkowski (K L : Set Space) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 3 = bodyVolume K → b ^ 3 = bodyVolume L →
    ∀ t : ℝ, 0 < t → (a + t * b) ^ 3 ≤ bodyVolume (K + t • L)

private theorem minkowski_subset_displaced (f γ : Direction → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wulff f + t • wulff γ ⊆ wulff (fun n => f n + t * γ n) := by
  rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ n
  rw [inner_add_left, real_inner_smul_left]
  exact add_le_add (hx n) (mul_le_mul_of_nonneg_left (hy n) ht)

private theorem volume_smul (K : Set Space) {r : ℝ} (hr : 0 ≤ r) :
    bodyVolume (r • K) = r ^ 3 * bodyVolume K := by
  simp [bodyVolume, Measure.real, abs_of_nonneg hr, finrank_euclideanSpace, pow_nonneg hr]

private theorem self_displacement (γ : Direction → ℝ) {r t : ℝ} (h : 0 < r + t) :
    bodyVolume (wulff (fun n => r * γ n + t * γ n)) =
      (r + t) ^ 3 * bodyVolume (wulff γ) := by
  simp_rw [← add_mul, wulff_scale γ h, volume_smul _ h.le]

private theorem self_variation (γ : Direction → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun t => bodyVolume (wulff (fun n => r * γ n + t * γ n)))
      (3 * r ^ 2 * bodyVolume (wulff γ)) (Ioi 0) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_add r).pow 3).mul_const (bodyVolume (wulff γ)))
  have h' : HasDerivAt (fun t : ℝ => (r + t) ^ 3 * bodyVolume (wulff γ))
      (3 * r ^ 2 * bodyVolume (wulff γ)) 0 := by simpa using h
  exact h'.hasDerivWithinAt.congr (fun t ht => self_displacement γ (add_pos hr ht))
    (self_displacement γ (by simpa using hr))

/-- On a homothetic Wulff body the surface integral is exactly three times its
volume divided by the scale. -/
theorem wulff_surfaceEnergy {γ : Direction → ℝ} {r : ℝ} (hr : 0 < r)
    {area : Measure Direction} (h : HasAreaVariation (fun n => r * γ n) γ area) :
    surfaceEnergy γ area = 3 * r ^ 2 * bodyVolume (wulff γ) :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi (0 : ℝ)) h.variation (self_variation γ hr)

/-- At any positive scale, every equal-volume competitor satisfying the geometric
variation and Brunn–Minkowski hypotheses has at least the surface energy of the
dilated Wulff crystal. Both integrals use the same unscaled physical tension. -/
theorem fixedVolume_surfaceEnergy_min {f γ : Direction → ℝ} (K : ModelAssumptions f)
    (W : ModelAssumptions γ) {r : ℝ} (hr : 0 < r) {areaK areaW : Measure Direction}
    (hK : HasAreaVariation f γ areaK) (hW : HasAreaVariation (fun n => r * γ n) γ areaW)
    (hvol : bodyVolume (wulff f) = bodyVolume (r • wulff γ))
    (hBM : BrunnMinkowski (wulff f) (wulff γ)) :
    surfaceEnergy γ areaW ≤ surfaceEnergy γ areaK := by
  let b := bodyVolume (wulff γ) ^ (3 : ℝ)⁻¹
  have hb : 0 ≤ b := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hb3 : b ^ 3 = bodyVolume (wulff γ) :=
    Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg (by decide : 3 ≠ 0)
  have ha3 : (r * b) ^ 3 = bodyVolume (wulff f) := by rw [mul_pow, hb3, hvol, volume_smul _ hr.le]
  let vW := fun t : ℝ => bodyVolume (wulff (fun n => r * γ n + t * γ n))
  let vK := fun t : ℝ => bodyVolume (wulff (fun n => f n + t * γ n))
  have heq : vW 0 = vK 0 := by
    simpa [vW, vK, wulff_scale γ hr] using hvol.symm
  have hle (t : ℝ) (ht : 0 < t) : vW t ≤ vK t := by
    have hbound := compact_of_bound (le_max_left 0 (K.outerRadius + t * W.outerRadius))
      (f := fun n => f n + t * γ n) (fun n => le_trans
        (add_le_add (K.upper n) (mul_le_mul_of_nonneg_left (W.upper n) ht.le)) (le_max_right _ _))
    calc
      vW t = (r + t) ^ 3 * bodyVolume (wulff γ) := self_displacement γ (add_pos hr ht)
      _ = (r * b + t * b) ^ 3 := by rw [← add_mul, mul_pow, hb3]
      _ ≤ bodyVolume (wulff f + t • wulff γ) := hBM _ _ (mul_nonneg hr.le hb) hb ha3 hb3 t ht
      _ ≤ vK t := measureReal_mono (minkowski_subset_displaced f γ ht.le) hbound.measure_lt_top.ne
  apply le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hW.variation)
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hK.variation)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change slope vW 0 t ≤ slope vK 0 t
  simp only [slope_def_field, sub_zero, heq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hle t ht) _) (le_of_lt ht)

/-- Support plot of the orthorhombic crystal with half-widths `a i`. -/
def orthorhombicTension (a : Fin 3 → ℝ) (n : Direction) : ℝ :=
  ∑ i, a i * |(n : Space) i|

private def axialNormal (i : Fin 3) (positive : Bool) : Direction :=
  ⟨EuclideanSpace.single i (if positive then 1 else -1),
    mem_sphere_zero_iff_norm.mpr (by cases positive <;> simp)⟩

private theorem tension_axial (a : Fin 3 → ℝ) (i : Fin 3) (p : Bool) :
    orthorhombicTension a (axialNormal i p) = a i := by
  cases p <;> simp [orthorhombicTension, axialNormal, PiLp.single_apply, apply_ite]

/-- Each of the two faces normal to axis `i` has area `4 (∏ wⱼ) / wᵢ`. -/
def orthorhombicArea (w : Fin 3 → ℝ) : Measure Direction :=
  ∑ i, ENNReal.ofReal (4 * (∏ j, w j) / w i) •
    (Measure.dirac (axialNormal i true) + Measure.dirac (axialNormal i false))

private theorem box_volume (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    bodyVolume (wulff (orthorhombicTension w)) = 8 * ∏ i, w i := by
  have heq : wulff (orthorhombicTension w) = WithLp.ofLp ⁻¹' Icc (-w) w := by
    ext x
    constructor
    · intro hx
      constructor
      · intro i
        have h := (hx (axialNormal i false)).trans_eq (tension_axial w i false)
        simpa [axialNormal, EuclideanSpace.inner_single_right] using (neg_le_neg h)
      · intro i
        have h := (hx (axialNormal i true)).trans_eq (tension_axial w i true)
        simpa [axialNormal, EuclideanSpace.inner_single_right] using h
    · intro hx n
      have h : -w ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ w := hx
      rw [PiLp.inner_apply]
      apply Finset.sum_le_sum
      intro i _
      have hxi : |x i| ≤ w i := abs_le.mpr ⟨h.1 i, h.2 i⟩
      calc
        _ = (n : Space) i * x i := rfl
        _ ≤ |(n : Space) i * x i| := le_abs_self _
        _ ≤ w i * |(n : Space) i| := by rw [abs_mul, mul_comm]; gcongr
  have hww : -w ≤ w := fun i => neg_le_self (hw i).le
  rw [bodyVolume, Measure.real, heq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hww]
  simp [Fin.prod_univ_three]
  ring

private theorem box_energy (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    surfaceEnergy (orthorhombicTension a) (orthorhombicArea w) =
      (8 * ∏ i, w i) * ∑ i, a i / w i := by
  have hi (n : Direction) : Integrable (orthorhombicTension a) (Measure.dirac n) :=
    integrable_dirac (by simp)
  unfold surfaceEnergy orthorhombicArea
  rw [integral_finsetSum_measure (fun i _ => ((hi _).add_measure (hi _)).smul_measure
    ENNReal.ofReal_ne_top), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have harea : 0 ≤ 4 * (∏ j, w j) / w i :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.prod_pos (fun j _ => hw j)).le) (hw i).le
  rw [integral_smul_measure, integral_add_measure (hi _) (hi _), integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal harea, smul_eq_mul, tension_axial, tension_axial]
  ring

/-- Unconditional crystalline case. With arbitrary positive axial tensions, among all
aligned orthorhombic boxes of the same Lebesgue volume the Wulff box minimizes the
integral over the six facets. This comparison uses only their dimensions and areas. -/
theorem orthorhombic_fixedVolume_min (a w : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hw : ∀ i, 0 < w i)
    (hv : bodyVolume (wulff (orthorhombicTension a)) =
      bodyVolume (wulff (orthorhombicTension w))) :
    surfaceEnergy (orthorhombicTension a) (orthorhombicArea a) ≤
      surfaceEnergy (orthorhombicTension a) (orthorhombicArea w) := by
  rw [box_volume a ha, box_volume w hw] at hv
  have hprod : (∏ i, a i / w i) = 1 := by
    rw [Finset.prod_div_distrib, show (∏ i, a i) = ∏ i, w i by linarith only [hv]]
    exact div_self (Finset.prod_pos (fun i _ => hw i)).ne'
  have hlog := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Real.log_le_sub_one_of_pos (div_pos (ha i) (hw i))
  rw [← Real.log_prod (fun i _ => (div_pos (ha i) (hw i)).ne'), hprod, Real.log_one,
    Finset.sum_sub_distrib] at hlog
  rw [box_energy a a ha, box_energy a w hw, hv]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Finset.prod_pos (fun i _ => hw i)).le)
  simpa [div_self (ha _).ne'] using sub_nonneg.mp hlog

private theorem bm_self (γ : Direction → ℝ) : BrunnMinkowski (wulff γ) (wulff γ) := by
  intro a b ha hb ha3 hb3 t ht
  have hab : a = b := (pow_left_inj₀ ha hb (by decide : 3 ≠ 0)).mp (ha3.trans hb3.symm)
  subst b
  have hsum := (wulff_convex γ).add_smul (show (0 : ℝ) ≤ 1 by norm_num) ht.le
  rw [one_smul] at hsum
  rw [← hsum, volume_smul _ (by linarith), ← ha3, ← mul_pow]
  exact le_of_eq (by ring)

/-- The unit ball with unit tension and its canonical spherical area measure satisfies
the variation and Brunn–Minkowski inputs and has strictly positive Lebesgue volume. -/
theorem model_exists : ∃ γ : Direction → ℝ, Nonempty (ModelAssumptions γ) ∧
    wulff γ = closedBall 0 1 ∧ 0 < bodyVolume (wulff γ) ∧
    HasAreaVariation γ γ (volume : Measure Space).toSphere ∧
    BrunnMinkowski (wulff γ) (wulff γ) := by
  let γ : Direction → ℝ := fun _ => 1
  have hball : wulff γ = closedBall 0 1 := isotropic_wulff zero_le_one
  have hvol : 0 < bodyVolume (wulff γ) := by
    rw [hball]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨γ, ⟨⟨1, 1, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl⟩⟩, hball, hvol,
    ⟨inferInstance, integrable_const _, ?_⟩, bm_self γ⟩
  have harea : surfaceEnergy γ (volume : Measure Space).toSphere = 3 * bodyVolume (wulff γ) := by
    simp [surfaceEnergy, γ, bodyVolume, isotropic_wulff zero_le_one,
      Measure.toSphere_real_apply_univ, Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      finrank_euclideanSpace]
  rw [harea]
  simpa using self_variation γ (r := 1) zero_lt_one

/-- The constitutive bounds give a compact convex crystal with a positive inradius
and with support below the polar plot in every direction. -/
theorem modelAssumptions_bridge {γ : Direction → ℝ} (M : ModelAssumptions γ) :
    Convex ℝ (wulff γ) ∧ IsCompact (wulff γ) ∧
    (∃ r > 0, closedBall 0 r ⊆ wulff γ) ∧ ∀ n, support (wulff γ) n ≤ γ n :=
  ⟨wulff_convex γ, wulff_isCompact M, ⟨_, M.positive, (wulff_ball_bounds M).1⟩,
    support_le_energy M⟩

end

end ChemPaperLib.MaterialsAndSolidState.WulffConstruction
