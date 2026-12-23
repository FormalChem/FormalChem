import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Chemlib.Dynamics.FirstIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The two-species Lotka–Volterra system

The positive-quadrant energy is a sum of two one-dimensional logarithmic potentials.
In logarithmic population coordinates each positive energy excess determines a unique
radius in every direction. Integrating the reciprocal angular speed gives physical time.

Reference: Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems,
and an Introduction to Chaos*, 3rd ed., Chapter 4.
-/

namespace FormalChem.Dynamics.LotkaVolterra

open Set Filter Topology MeasureTheory Chemlib.Dynamics.FirstIntegrals
open scoped Interval
noncomputable section

/-- Birth, predation, predator mortality and conversion rates, respectively. -/
structure Rates where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hδ : 0 < δ

variable (p : Rates)

def quadrant : Set Plane := {z | 0 < z.1 ∧ 0 < z.2}

def field (z : Plane) : Plane :=
  (z.1 * (p.α - p.β * z.2), z.2 * (p.δ * z.1 - p.γ))

def equilibrium : Plane := (p.γ / p.δ, p.α / p.β)

def energy (z : Plane) : ℝ :=
  p.δ * z.1 - p.γ * Real.log z.1 + (p.β * z.2 - p.α * Real.log z.2)

def sublevel (c : ℝ) : Set Plane := {z ∈ quadrant | energy p z ≤ c}

theorem equilibrium_mem : equilibrium p ∈ quadrant :=
  ⟨div_pos p.hγ p.hδ, div_pos p.hα p.hβ⟩

theorem field_equilibrium : field p (equilibrium p) = 0 := by
  ext <;> dsimp [field, equilibrium] <;> field_simp [p.hβ.ne', p.hδ.ne'] <;> ring

theorem field_eq_zero_iff {z : Plane} (hz : z ∈ quadrant) :
    field p z = 0 ↔ z = equilibrium p := by
  refine ⟨fun h => ?_, fun h => h ▸ field_equilibrium p⟩
  have hx : z.1 * (p.α - p.β * z.2) = 0 := congrArg Prod.fst h
  have hy : z.2 * (p.δ * z.1 - p.γ) = 0 := congrArg Prod.snd h
  have h₁ := (mul_eq_zero.mp hx).resolve_left hz.1.ne'
  have h₂ := (mul_eq_zero.mp hy).resolve_left hz.2.ne'
  exact Prod.ext ((eq_div_iff p.hδ.ne').mpr (by linarith))
    ((eq_div_iff p.hβ.ne').mpr (by linarith))

private theorem energy_diff {z : Plane} (hz : z ∈ quadrant) :
    DifferentiableAt ℝ (energy p) z := by
  have hx : z.1 ≠ 0 := hz.1.ne'
  have hy : z.2 ≠ 0 := hz.2.ne'
  unfold energy
  fun_prop (disch := assumption)

theorem lieDerivative_zero {z : Plane} (hz : z ∈ quadrant) :
    lieDerivative (field p) (energy p) z = 0 := by
  let X := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  let Y := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hx : z.1 ≠ 0 := hz.1.ne'
  have hy : z.2 ≠ 0 := hz.2.ne'
  have hd := ((X.const_mul p.δ).sub ((X.log hx).const_mul p.γ)).add
    ((Y.const_mul p.β).sub ((Y.log hy).const_mul p.α))
  change (fderiv ℝ _ z) _ = 0
  rw [show fderiv ℝ (energy p) z = _ from hd.fderiv]
  simp [field, smul_eq_mul, hx, hy]
  field_simp
  ring

theorem energy_hasDerivAt {u : ℝ → Plane} {t : ℝ} (hu : HasDerivAt u (field p (u t)) t)
    (hp : u t ∈ quadrant) : HasDerivAt (energy p ∘ u) 0 t := by
  simpa [lieDerivative_zero p hp] using hasDerivAt_along_trajectory (energy_diff p hp) hu

theorem energy_conserved {u : ℝ → Plane} {J : Set ℝ} (hJ : Convex ℝ J)
    (hu : IsTrajectoryOn (field p) u J) (hq : MapsTo u J quadrant)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : energy p (u t) = energy p (u s) :=
  firstIntegral_constant hJ hu (fun _ h => energy_diff p (hq h))
    (fun _ h => lieDerivative_zero p (hq h)) hs ht

theorem energy_strictConvexOn : StrictConvexOn ℝ quadrant (energy p) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi 0), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 hx.1 hy.1 ha.le hb.le hab
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 hx.2 hy.2 ha.le hb.le hab
  change p.δ * (a*x.1 + b*y.1) - p.γ * Real.log (a*x.1 + b*y.1) +
    (p.β * (a*x.2 + b*y.2) - p.α * Real.log (a*x.2 + b*y.2)) < a * energy p x + b * energy p y
  unfold energy
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun h => hxy (Prod.ext he h)
    have h := strictConcaveOn_log_Ioi.2 hx.2 hy.2 hn ha hb hab
    simp only [smul_eq_mul] at h h1
    linarith only [mul_le_mul_of_nonneg_left h1 p.hγ.le, mul_lt_mul_of_pos_left h p.hα]
  · have h := strictConcaveOn_log_Ioi.2 hx.1 hy.1 he ha hb hab
    simp only [smul_eq_mul] at h h2
    linarith only [mul_le_mul_of_nonneg_left h2 p.hα.le, mul_lt_mul_of_pos_left h p.hγ]

private def gap (x : ℝ) := x - 1 - Real.log x

private theorem gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

private theorem gap_pos {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) : 0 < gap x :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos hx hn)

private theorem energy_gap {z : Plane} (hz : z ∈ quadrant) :
    energy p z - energy p (equilibrium p) =
      p.γ * gap (z.1 / (equilibrium p).1) + p.α * gap (z.2 / (equilibrium p).2) := by
  have he := equilibrium_mem p
  simp only [gap, Real.log_div hz.1.ne' he.1.ne', Real.log_div hz.2.ne' he.2.ne', energy]
  dsimp [equilibrium]
  field_simp [p.hδ.ne', p.hβ.ne', p.hγ.ne', p.hα.ne']
  ring

theorem strict_minimum {z : Plane} (hz : z ∈ quadrant) (hn : z ≠ equilibrium p) :
    energy p (equilibrium p) < energy p z := by
  have he := equilibrium_mem p
  have hx := div_pos hz.1 he.1
  have hy := div_pos hz.2 he.2
  apply sub_pos.mp
  rw [energy_gap p hz]
  by_cases h : z.1 = (equilibrium p).1
  · have h' : z.2 ≠ (equilibrium p).2 := fun e => hn (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (mul_nonneg p.hγ.le (gap_nonneg hx))
      (mul_pos p.hα (gap_pos hy (fun e => h' ((div_eq_one_iff_eq he.2.ne').mp e))))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos p.hγ (gap_pos hx (fun e => h ((div_eq_one_iff_eq he.1.ne').mp e))))
      (mul_nonneg p.hα.le (gap_nonneg hy))

private theorem gap_bounds {x k : ℝ} (hx : 0 < x) (h : gap x ≤ k) :
    Real.exp (-k - 1) ≤ x ∧ x ≤ 2 * (k + Real.log 2) := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : 0 < (2 : ℝ)))
  rw [Real.log_div hx.ne' (by norm_num)] at ht
  dsimp [gap] at h
  exact ⟨(Real.le_log_iff_exp_le hx).mp (by linarith), by linarith⟩

/-- Population bounds expressed in terms of the energy excess and the equilibrium. -/
theorem sublevel_bounds {c : ℝ} {z : Plane} (hz : z ∈ sublevel p c) :
    let e := equilibrium p
    let k := c - energy p e
    z ∈ Icc (e.1 * Real.exp (-(k / p.γ) - 1), e.2 * Real.exp (-(k / p.α) - 1))
      (e.1 * (2 * (k / p.γ + Real.log 2)), e.2 * (2 * (k / p.α + Real.log 2))) := by
  let e := equilibrium p
  have he := equilibrium_mem p
  have hx := div_pos hz.1.1 he.1
  have hy := div_pos hz.1.2 he.2
  have hg := energy_gap p hz.1
  have hle := hz.2
  change energy p z ≤ c at hle
  have hX := gap_bounds hx (k := (c - energy p e) / p.γ) ((le_div_iff₀ p.hγ).mpr (by
    dsimp [e]; linarith [mul_nonneg p.hα.le (gap_nonneg hy)]))
  have hY := gap_bounds hy (k := (c - energy p e) / p.α) ((le_div_iff₀ p.hα).mpr (by
    dsimp [e]; linarith [mul_nonneg p.hγ.le (gap_nonneg hx)]))
  exact ⟨⟨by simpa [mul_comm] using (le_div_iff₀ he.1).mp hX.1,
    by simpa [mul_comm] using (le_div_iff₀ he.2).mp hY.1⟩,
    ⟨by simpa [mul_comm] using (div_le_iff₀ he.1).mp hX.2,
    by simpa [mul_comm] using (div_le_iff₀ he.2).mp hY.2⟩⟩

theorem compact_sublevel (c : ℝ) : IsCompact (sublevel p c) := by
  let e := equilibrium p
  let k := c - energy p e
  let lo : Plane := (e.1 * Real.exp (-(k / p.γ) - 1), e.2 * Real.exp (-(k / p.α) - 1))
  let hi : Plane := (e.1 * (2 * (k / p.γ + Real.log 2)), e.2 * (2 * (k / p.α + Real.log 2)))
  have hbox : Icc lo hi ⊆ quadrant := fun _ hz =>
    ⟨lt_of_lt_of_le (mul_pos (equilibrium_mem p).1 (Real.exp_pos _)) hz.1.1,
     lt_of_lt_of_le (mul_pos (equilibrium_mem p).2 (Real.exp_pos _)) hz.1.2⟩
  have heq : sublevel p c = Icc lo hi ∩ (energy p ⁻¹' Iic c) :=
    Set.Subset.antisymm (fun _ hz => ⟨sublevel_bounds p hz, hz.2⟩)
      (fun _ hz => ⟨hbox hz.1, hz.2⟩)
  rw [heq]
  apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
  exact isClosed_Icc.isClosed_le (fun z hz => (energy_diff p (hbox hz)).continuousAt.continuousWithinAt) continuousOn_const

/-- A solution stays in its positive sublevel on the whole time interval.
Compactness makes the set of such times closed. Local conservation makes it open. -/
theorem sublevel_invariant {u : ℝ → Plane} {J : Set ℝ} (hJ : Convex ℝ J)
    (hu : IsTrajectoryOn (field p) u J) {s c : ℝ} (hs : s ∈ J) (hi : u s ∈ sublevel p c) :
    MapsTo u J (sublevel p c) := by
  have hcont : ContinuousOn u J := fun t ht => (hu t ht).continuousWithinAt
  let K := (fun t : J => u t) ⁻¹' sublevel p c
  have hclosed : IsClosed K := (compact_sublevel p c).isClosed.preimage hcont.domRestrict
  have hopen : IsOpen K := by
    apply Metric.isOpen_iff.mpr
    intro t ht
    have hquad : IsOpen quadrant := by
      change IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      exact isOpen_Ioi.prod isOpen_Ioi
    have hpos := (hcont t t.property).preimage_mem_nhdsWithin (hquad.mem_nhds ht.1)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpos
    refine ⟨r, hr, fun v hv => ?_⟩
    let I := Metric.ball (t : ℝ) r ∩ J
    have hI : Convex ℝ I := (convex_ball _ _).inter hJ
    have htI : (t : ℝ) ∈ I := ⟨Metric.mem_ball_self hr,t.property⟩
    have hvI : (v : ℝ) ∈ I := ⟨hv,v.property⟩
    have he := energy_conserved p hI (fun b hb => (hu b hb.2).mono inter_subset_right) hball htI hvI
    exact ⟨hball hvI, he.trans_le ht.2⟩
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  have h := (show IsClopen K from ⟨hclosed,hopen⟩).eq_univ ⟨⟨s,hs⟩,hi⟩
  exact fun t ht => (show (⟨t,ht⟩ : J) ∈ K from h.symm ▸ mem_univ _)

theorem compact_level (c : ℝ) : IsCompact {z ∈ quadrant | energy p z = c} := by
  have heq : {z ∈ quadrant | energy p z = c} = sublevel p c ∩ energy p ⁻¹' {c} :=
    Set.Subset.antisymm (fun _ hz => ⟨⟨hz.1, hz.2.le⟩, hz.2⟩) (fun _ hz => ⟨hz.1.1, hz.2⟩)
  rw [heq]
  apply (compact_sublevel p c).of_isClosed_subset _ inter_subset_left
  exact (compact_sublevel p c).isClosed.isClosed_eq (fun z hz => (energy_diff p hz.1).continuousAt.continuousWithinAt) continuousOn_const

/-- Lyapunov stability on arbitrary time intervals containing the initial time. -/
theorem stable {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ {u : ℝ → Plane} {J : Set ℝ},
    Convex ℝ J → 0 ∈ J → IsTrajectoryOn (field p) u J → u 0 ∈ quadrant →
    dist (u 0) (equilibrium p) < η → ∀ t ∈ J, dist (u t) (equilibrium p) < ε := by
  let e := equilibrium p
  let K := sublevel p (energy p e + 1) ∩ (Metric.ball e ε)ᶜ
  have hK : IsCompact K := (compact_sublevel p _).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨b, hb, hsmall⟩ : ∃ b > energy p e, ∀ z ∈ quadrant, energy p z < b → z ∈ Metric.ball e ε := by
    by_cases hn : K.Nonempty
    · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hn
        (show ContinuousOn (energy p) K from fun z hz => (energy_diff p hz.1.1).continuousAt.continuousWithinAt)
      have hne : a ≠ e := fun h => ha.2 (h ▸ Metric.mem_ball_self hε)
      refine ⟨min (energy p a) (energy p e + 1), lt_min (strict_minimum p ha.1.1 hne) (by linarith), ?_⟩
      intro z hz h
      by_contra h'
      exact (not_lt_of_ge (hmin (show z ∈ K from ⟨⟨hz, (lt_min_iff.mp h).2.le⟩, h'⟩))) (lt_min_iff.mp h).1
    · exact ⟨energy p e + 1, by linarith, fun z hz h => by
        by_contra h'
        exact hn ⟨z, ⟨hz, h.le⟩, h'⟩⟩
  have hnb := (energy_diff p (equilibrium_mem p)).continuousAt.preimage_mem_nhds (Iio_mem_nhds hb)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨η, hη, fun {u J} hJ h0 hu hq hi t ht => ?_⟩
  have hstay := sublevel_invariant p hJ hu h0 (show u 0 ∈ sublevel p (energy p (u 0)) from ⟨hq, le_rfl⟩) ht
  exact hsmall _ hstay.1 (hstay.2.trans_lt (hball hi))

theorem no_convergence {u : ℝ → Plane} (hu : IsTrajectoryOn (field p) u (Ici 0))
    (hp : u 0 ∈ quadrant) (hn : u 0 ≠ equilibrium p) :
    ¬ Tendsto u atTop (𝓝 (equilibrium p)) := by
  intro h
  have hq : MapsTo u (Ici 0) quadrant := fun _ ht =>
    (sublevel_invariant p (convex_Ici 0) hu (by simp : (0 : ℝ) ∈ Ici 0)
      (show u 0 ∈ sublevel p (energy p (u 0)) from ⟨hp, le_rfl⟩) ht).1
  have he := (energy_diff p (equilibrium_mem p)).continuousAt.tendsto.comp h
  exact (strict_minimum p hp hn).ne
    (tendsto_nhds_unique_of_eventuallyEq he tendsto_const_nhds
      ((eventually_ge_atTop 0).mono fun _ ht => energy_conserved p (convex_Ici 0) hu hq (by simp) ht))

/-- One return to the initial state suffices for the two exact time averages. -/
theorem time_averages {u : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (field p (u t)) t) (hq : MapsTo u (Icc 0 T) quadrant)
    (hret : u T = u 0) :
    (1 / T) * (∫ t in 0..T, (u t).1) = (equilibrium p).1 ∧
    (1 / T) * (∫ t in 0..T, (u t).2) = (equilibrium p).2 := by
  have hI := uIcc_of_le hT.le
  have hcont : ContinuousOn u (uIcc 0 T) := hI ▸ fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have X : ContinuousOn (fun s => (u s).1) (uIcc 0 T) := continuous_fst.continuousOn.comp hcont (mapsTo_univ _ _)
  have Y : ContinuousOn (fun s => (u s).2) (uIcc 0 T) := continuous_snd.continuousOn.comp hcont (mapsTo_univ _ _)
  have hx (t) (ht : t ∈ uIcc 0 T) : HasDerivAt (fun s => Real.log (u s).1) (p.α - p.β * (u t).2) t := by
    rw [hI] at ht
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u t)).comp_hasDerivAt t (hu t ht)
    simpa [field, mul_div_cancel_left₀, (hq ht).1.ne'] using hd.log (hq ht).1.ne'
  have hy (t) (ht : t ∈ uIcc 0 T) : HasDerivAt (fun s => Real.log (u s).2) (p.δ * (u t).1 - p.γ) t := by
    rw [hI] at ht
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u t)).comp_hasDerivAt t (hu t ht)
    simpa [field, mul_div_cancel_left₀, (hq ht).2.ne'] using hd.log (hq ht).2.ne'
  have A := intervalIntegral.integral_eq_sub_of_hasDerivAt hx
    ((continuousOn_const.sub (continuousOn_const.mul Y)).intervalIntegrable)
  have B := intervalIntegral.integral_eq_sub_of_hasDerivAt hy
    (((continuousOn_const.mul X).sub continuousOn_const).intervalIntegrable)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (Y.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hret] at A
  rw [intervalIntegral.integral_sub (X.intervalIntegrable.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hret] at B
  simp only [sub_self, sub_zero, smul_eq_mul] at A B
  constructor <;> dsimp [equilibrium] <;> field_simp [hT.ne', p.hδ.ne', p.hβ.ne'] <;> linarith

/-- Equal per-capita harvesting raises the prey mean and lowers the predator mean. -/
theorem harvesting_shift {h : ℝ} (hh : 0 < h) (ha : h < p.α) :
    let q : Rates := ⟨p.α - h, p.β, p.γ + h, p.δ, sub_pos.mpr ha, p.hβ, add_pos p.hγ hh, p.hδ⟩
    (equilibrium p).1 < (equilibrium q).1 ∧ (equilibrium q).2 < (equilibrium p).2 :=
  ⟨(div_lt_div_iff_of_pos_right p.hδ).mpr (by linarith),
    (div_lt_div_iff_of_pos_right p.hβ).mpr (by linarith)⟩

/-- Columns of the Fréchet derivative at the positive equilibrium in population coordinates. -/
def jacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := fderiv ℝ (field p) (equilibrium p)
  !![(D (1, 0)).1, (D (0, 1)).1; (D (1, 0)).2, (D (0, 1)).2]

theorem jacobian_eq : jacobian p =
    !![0, -(p.β * (equilibrium p).1); p.δ * (equilibrium p).2, 0] := by
  let X := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := equilibrium p)
  let Y := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := equilibrium p)
  have hd := (X.mul ((hasFDerivAt_const p.α _).sub (Y.const_mul p.β))).prodMk
    (Y.mul ((X.const_mul p.δ).sub (hasFDerivAt_const p.γ _)))
  unfold jacobian
  rw [show fderiv ℝ (field p) (equilibrium p) = _ from hd.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [equilibrium, smul_eq_mul] <;>
    field_simp [p.hβ.ne', p.hδ.ne'] <;> ring

theorem jacobian_invariants : (jacobian p).trace = 0 ∧ (jacobian p).det = p.α * p.γ ∧
    0 < (jacobian p).det := by
  rw [jacobian_eq]
  have h : (!![0, -(p.β * (equilibrium p).1); p.δ * (equilibrium p).2, 0]).det = p.α * p.γ := by
    simp [Matrix.det_fin_two, equilibrium]
    field_simp [p.hδ.ne', p.hβ.ne']
  exact ⟨by simp [Matrix.trace_fin_two], h, h ▸ mul_pos p.hα p.hγ⟩

/-- The roots of the complex characteristic polynomial are the imaginary conjugate pair. -/
theorem jacobian_spectrum (w : ℂ) :
    ((jacobian p).charpoly.map (algebraMap ℝ ℂ)).IsRoot w ↔
    w = Real.sqrt (p.α * p.γ) * Complex.I ∨ w = -(Real.sqrt (p.α * p.γ) * Complex.I) := by
  have hsq : (Real.sqrt (p.α * p.γ) : ℂ) ^ 2 = (p.α : ℂ) * p.γ := by
    exact_mod_cast Real.sq_sqrt (mul_pos p.hα p.hγ).le
  have hv : ((Real.sqrt (p.α * p.γ) : ℂ) * Complex.I) ^ 2 = -((p.α : ℂ) * p.γ) := by
    rw [mul_pow, hsq, Complex.I_sq]; ring
  simp only [Matrix.charpoly_fin_two, (jacobian_invariants p).1, (jacobian_invariants p).2.1,
    map_zero, zero_mul, sub_zero, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
  push_cast
  rw [← sq_eq_sq_iff_eq_or_eq_neg, hv]
  constructor <;> intro h <;> linear_combination h


private def potential (v : ℝ) := Real.exp v - 1 - v

private theorem potential_nonneg (v : ℝ) : 0 ≤ potential v := by
  dsimp [potential]
  linarith [Real.add_one_le_exp v]

private theorem potential_deriv (v : ℝ) : HasDerivAt potential (Real.exp v - 1) v := by
  exact ((Real.hasDerivAt_exp v).sub_const 1).sub (hasDerivAt_id v)

private def rayEnergy (p : Rates) (q : Plane) : ℝ :=
  p.γ * potential (q.2 * Real.cos q.1) + p.α * potential (q.2 * Real.sin q.1)

private def radialSlope (p : Rates) (t r : ℝ) : ℝ :=
  p.γ * (Real.exp (r * Real.cos t) - 1) * Real.cos t +
  p.α * (Real.exp (r * Real.sin t) - 1) * Real.sin t

private theorem radial_deriv (t r : ℝ) :
    HasDerivAt (fun s => rayEnergy p (t,s)) (radialSlope p t r) r := by
  have hd (a : ℝ) := (potential_deriv (r * a)).comp r ((hasDerivAt_id r).mul_const a)
  convert ((hd (Real.cos t)).const_mul p.γ).add ((hd (Real.sin t)).const_mul p.α) using 1
  · rfl
  · dsimp [radialSlope]; ring

private theorem radial_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < radialSlope p t r := by
  have h {a : ℝ} (ha : a ≠ 0) : 0 < (Real.exp (r * a) - 1) * a := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hr hn))) hn
    · exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hp))) hp
  have hn (a : ℝ) : 0 ≤ (Real.exp (r * a) - 1) * a := by
    by_cases h₀ : a = 0
    · simp [h₀]
    · exact (h h₀).le
  dsimp [radialSlope]
  simp only [mul_assoc]
  by_cases hc : Real.cos t = 0
  · have hs : Real.sin t ≠ 0 := by
      intro hs
      simpa [hc, hs] using Real.sin_sq_add_cos_sq t
    exact add_pos_of_nonneg_of_pos (mul_nonneg p.hγ.le (hn _)) (mul_pos p.hα (h hs))
  · exact add_pos_of_pos_of_nonneg (mul_pos p.hγ (h hc)) (mul_nonneg p.hα.le (hn _))

private theorem ray_mono (t : ℝ) :
    StrictMonoOn (fun r => rayEnergy p (t,r)) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun r _ => (radial_deriv p t r).continuousAt.continuousWithinAt)
  intro r hr
  rw [(radial_deriv p t r).deriv]
  exact radial_pos p t (by simpa using hr)

private theorem potential_unbounded {a : ℝ} (ha : a ≠ 0) (K : ℝ) :
    ∃ r ≥ 0, K < potential (r*a) := by
  let M := |K + 1| + |2 * (K + Real.log 2)| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M / |a|, (div_pos hM (abs_pos.mpr ha)).le, ?_⟩
  by_contra! h
  set v := M / |a| * a
  have hv : |v| = M := by simp [v, abs_mul, abs_of_pos (div_pos hM (abs_pos.mpr ha)), ha]
  have hb := gap_bounds (Real.exp_pos v) (k := K) (by simpa [gap, potential, v] using h)
  have hl := Real.log_le_log (Real.exp_pos _) hb.1
  rw [Real.log_exp, Real.log_exp] at hl
  have hu := (Real.add_one_le_exp v).trans hb.2
  have hv' : |v| < M := abs_lt.mpr ⟨by dsimp [M]; linarith [le_abs_self (K+1), abs_nonneg (2*(K+Real.log 2))],
    by dsimp [M]; linarith [le_abs_self (2*(K+Real.log 2)), abs_nonneg (K+1)]⟩
  exact hv'.ne hv

private theorem ray_hits {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ∃ r > 0, rayEnergy p (t,r) = k := by
  obtain ⟨R, hR, hhigh⟩ : ∃ R ≥ 0, k < rayEnergy p (t,R) := by
    by_cases hc : Real.cos t = 0
    · have hs : Real.sin t ≠ 0 := fun hs => by simpa [hc, hs] using Real.sin_sq_add_cos_sq t
      obtain ⟨R,hR,h⟩ := potential_unbounded hs (k / p.α)
      refine ⟨R, hR, ?_⟩
      dsimp [rayEnergy]
      linarith [(div_lt_iff₀ p.hα).mp h, mul_nonneg p.hγ.le (potential_nonneg (R * Real.cos t))]
    · obtain ⟨R,hR,h⟩ := potential_unbounded hc (k / p.γ)
      refine ⟨R, hR, ?_⟩
      dsimp [rayEnergy]
      linarith [(div_lt_iff₀ p.hγ).mp h, mul_nonneg p.hα.le (potential_nonneg (R * Real.sin t))]
  have hz : rayEnergy p (t,0) = 0 := by simp [rayEnergy, potential]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hR
    (show ContinuousOn (fun s => rayEnergy p (t,s)) (Icc 0 R) from
      fun s _ => (radial_deriv p t s).continuousAt.continuousWithinAt)
    (show k ∈ Icc (rayEnergy p (t,0)) (rayEnergy p (t,R)) from ⟨hz.trans_le hk.le,hhigh.le⟩)
  exact ⟨r,hr.1.lt_of_ne (fun h => hk.ne (hz.symm.trans (h ▸ he))),he⟩

private def radius {k : ℝ} (hk : 0 < k) (t : ℝ) := (ray_hits p hk t).choose

private theorem radius_spec {k : ℝ} (hk : 0 < k) (t : ℝ) :
    0 < radius p hk t ∧ rayEnergy p (t, radius p hk t) = k :=
  (ray_hits p hk t).choose_spec

private theorem radius_unique {k : ℝ} (hk : 0 < k) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (he : rayEnergy p (t,r) = k) : r = radius p hk t :=
  (ray_mono p t).injOn hr (radius_spec p hk t).1.le (he.trans (radius_spec p hk t).2.symm)

private theorem radius_periodic {k : ℝ} (hk : 0 < k) :
    Function.Periodic (radius p hk) (2 * Real.pi) := by
  intro t
  apply radius_unique p hk t (radius_spec p hk _).1.le
  simpa [rayEnergy] using (radius_spec p hk (t + 2 * Real.pi)).2

private theorem radius_diff {k : ℝ} (hk : 0 < k) (t : ℝ) :
    DifferentiableAt ℝ (radius p hk) t := by
  let r := radius p hk t
  have hs := radius_spec p hk t
  have hc : ContDiffAt ℝ 1 (rayEnergy p) (t,r) := by unfold rayEnergy potential; fun_prop
  have hrad := hc.differentiableAt one_ne_zero |>.hasFDerivAt.comp r (hasFDerivAt_prodMk_right t r)
  have hpos := radial_pos p t hs.1
  have hi : (fderiv ℝ (rayEnergy p) (t,r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hh := hrad.unique ((radial_deriv p t r).hasFDerivAt_equiv hpos.ne')
    rw [hh]
    exact ContinuousLinearMap.isInvertible_equiv
  let g := hc.implicitFunction one_ne_zero hi
  have hgd : DifferentiableAt ℝ g t :=
    (hc.contDiffAt_implicitFunction one_ne_zero hi).differentiableAt one_ne_zero
  have hgt : g t = r := hc.implicitFunction_apply_self one_ne_zero hi
  have hgp := hgd.continuousAt.eventually (lt_mem_nhds (show 0 < g t by rw [hgt]; exact hs.1))
  apply hgd.congr_of_eventuallyEq
  filter_upwards [hgp, hc.eventually_apply_implicitFunction one_ne_zero hi] with s hp he
  exact (radius_unique p hk s hp.le (he.trans hs.2)).symm


/-- The inverse of the accumulated physical time is a global differentiable phase. -/
private theorem phase_clock {w : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hw : Continuous w)
    (hp : ∀ t, 0 < w t) (hper : Function.Periodic w P) :
    ∃ T > 0, ∃ θ : ℝ → ℝ, Function.Surjective θ ∧
      (∀ t, HasDerivAt θ (w (θ t))⁻¹ t) ∧ ∀ t, θ (t + T) = θ t + P := by
  let f (s : ℝ) := ∫ a in 0..s, w a
  have hd (s : ℝ) : HasDerivAt f (w s) s := intervalIntegral.integral_hasDerivAt_right
    (hw.intervalIntegrable _ _) hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hm := strictMono_of_deriv_pos (fun s => (hd s).deriv ▸ hp s)
  have hT : 0 < f P := intervalIntegral.intervalIntegral_pos_of_pos (hw.intervalIntegrable _ _) hp hP
  have hsur : Function.Surjective f := (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).surjective
    (hper.tendsto_atTop_intervalIntegral_of_pos hT hP) (hper.tendsto_atBot_intervalIntegral_of_pos hT hP)
  let e := hm.orderIsoOfSurjective f hsur
  have hright (s : ℝ) : f (e.symm s) = s := e.apply_symm_apply s
  refine ⟨f P, hT, e.symm, e.symm.surjective, fun s =>
    (hd _).of_local_left_inverse e.symm.continuous.continuousAt (hp _).ne' (.of_forall hright), ?_⟩
  intro t
  apply hm.injective
  rw [hright]
  calc
    t + f P = f (e.symm t) + f P := by rw [hright]
    _ = f (e.symm t + P) := by
      simpa only [f, zero_add] using
        (hper.intervalIntegral_add_eq_add 0 (e.symm t) (fun a b => hw.intervalIntegrable a b)).symm

private def population (p : Rates) (z : Plane) : Plane :=
  ((equilibrium p).1 * Real.exp z.1, (equilibrium p).2 * Real.exp z.2)

private theorem population_energy (z : Plane) :
    energy p (population p z) - energy p (equilibrium p) =
      p.γ * potential z.1 + p.α * potential z.2 := by
  have he := equilibrium_mem p
  have hp : population p z ∈ quadrant := ⟨mul_pos he.1 (Real.exp_pos _), mul_pos he.2 (Real.exp_pos _)⟩
  rw [energy_gap p hp]
  simp [population, gap, potential, he.1.ne', he.2.ne', mul_div_cancel_left₀]

private def logCurve {k : ℝ} (hk : 0 < k) (t : ℝ) : Plane :=
  (radius p hk t * Real.cos t, radius p hk t * Real.sin t)

private def clockDensity {k : ℝ} (hk : 0 < k) (t : ℝ) : ℝ :=
  radius p hk t / radialSlope p t (radius p hk t)

private theorem logCurve_deriv {k : ℝ} (hk : 0 < k) (t : ℝ) :
    let z := logCurve p hk t
    let w := clockDensity p hk t
    HasDerivAt (logCurve p hk) (-(p.α * (Real.exp z.2 - 1)) * w,
      (p.γ * (Real.exp z.1 - 1)) * w) t := by
  let r := radius p hk
  let X (s : ℝ) := r s * Real.cos s
  let Y (s : ℝ) := r s * Real.sin s
  let A := p.γ * (Real.exp (X t) - 1)
  let B := p.α * (Real.exp (Y t) - 1)
  let D := radialSlope p t (r t)
  have hD : D ≠ 0 := (radial_pos p t (radius_spec p hk t).1).ne'
  have hD' : D = A * Real.cos t + B * Real.sin t := rfl
  let dx := deriv r t * Real.cos t + r t * (-Real.sin t)
  let dy := deriv r t * Real.sin t + r t * Real.cos t
  have hr : HasDerivAt r (deriv r t) t := (radius_diff p hk t).hasDerivAt
  have hx : HasDerivAt X dx t := hr.mul (Real.hasDerivAt_cos t)
  have hy : HasDerivAt Y dy t := hr.mul (Real.hasDerivAt_sin t)
  have hE : HasDerivAt (fun s => rayEnergy p (s,r s)) (A*dx+B*dy) t := by
    convert (((potential_deriv _).comp t hx).const_mul p.γ).add
      (((potential_deriv _).comp t hy).const_mul p.α) using 1
    · rfl
    · dsimp [A,B]; ring
  have hz : A * dx + B * dy = 0 := by
    have he : (fun s => rayEnergy p (s,r s)) = fun _ => k := funext fun s => (radius_spec p hk s).2
    rw [he] at hE
    exact hE.unique (hasDerivAt_const t k)
  have hcross : Real.cos t * dy - Real.sin t * dx = r t := by
    dsimp [dy,dx]; linear_combination r t * Real.sin_sq_add_cos_sq t
  change HasDerivAt _ (-B * (r t / D), A * (r t / D)) t
  convert hx.prodMk hy using 1
  · rfl
  · congr 1
    · field_simp [hD]; rw [hD']; linear_combination -Real.cos t * hz + B * hcross
    · field_simp [hD]; rw [hD']; linear_combination -Real.sin t * hz - A * hcross


private theorem curve_range {k : ℝ} (hk : 0 < k) :
    range (population p ∘ logCurve p hk) =
      {z ∈ quadrant | energy p z = energy p (equilibrium p) + k} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    have he := equilibrium_mem p
    refine ⟨⟨mul_pos he.1 (Real.exp_pos _), mul_pos he.2 (Real.exp_pos _)⟩, ?_⟩
    have h := population_energy p (logCurve p hk t)
    have hr := (radius_spec p hk t).2
    change energy p (population p (logCurve p hk t)) = _
    change p.γ * potential (logCurve p hk t).1 + p.α * potential (logCurve p hk t).2 = k at hr
    linarith
  · rintro ⟨hz, hE⟩
    let e := equilibrium p
    let a : ℂ := ⟨Real.log (z.1 / e.1), Real.log (z.2 / e.2)⟩
    have he := equilibrium_mem p
    have hx := Real.exp_log (div_pos hz.1 he.1)
    have hy := Real.exp_log (div_pos hz.2 he.2)
    have hpop : population p (a.re, a.im) = z := by
      ext <;> simp [population, a, e, hx, hy, mul_div_cancel₀, he.1.ne', he.2.ne']
    have hpot := population_energy p (a.re, a.im)
    rw [hpop] at hpot
    have hr : ‖a‖ = radius p hk a.arg := by
      apply radius_unique p hk _ (norm_nonneg _)
      simp only [rayEnergy, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      dsimp only at hpot
      change energy p z = energy p (equilibrium p) + k at hE
      linarith
    refine ⟨a.arg, ?_⟩
    simpa only [Function.comp_apply, logCurve, ← hr, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg] using hpop

/-- Every level above the minimum is the entire image of a positive-period solution.
The phase runs through all angles and the time change has strictly positive derivative. -/
theorem level_is_periodic_orbit {c : ℝ} (hc : energy p (equilibrium p) < c) :
    ∃ u : ℝ → Plane, IsTrajectory (field p) u ∧
      (∃ T > 0, Function.Periodic u T) ∧ range u = {z ∈ quadrant | energy p z = c} := by
  let k := c - energy p (equilibrium p)
  have hk : 0 < k := sub_pos.mpr hc
  let w := clockDensity p hk
  have hwp (s : ℝ) : 0 < w s := div_pos (radius_spec p hk s).1 (radial_pos p s (radius_spec p hk s).1)
  have hrad : Continuous (radius p hk) := continuous_iff_continuousAt.mpr fun s => (radius_diff p hk s).continuousAt
  have hw : Continuous w := by
    apply hrad.div
    · dsimp [radialSlope]; fun_prop
    · exact fun s => (radial_pos p s (radius_spec p hk s).1).ne'
  have hr := radius_periodic p hk
  have hp : Function.Periodic w (2 * Real.pi) := by
    intro t
    simp [w, clockDensity, radialSlope, hr t]
  obtain ⟨T,hT,θ,hsur,hθ,hper⟩ := phase_clock (mul_pos two_pos Real.pi_pos) hw hwp hp
  let v := logCurve p hk ∘ θ
  let u := population p ∘ v
  refine ⟨u, ?_, ⟨T,hT,?_⟩, ?_⟩
  · intro t
    have h := (logCurve_deriv p hk (θ t)).scomp t (hθ t)
    have hv : HasDerivAt v (-(p.α * (Real.exp (v t).2 - 1)), p.γ * (Real.exp (v t).1 - 1)) t := by
      convert h using 1
      ext <;> simp [v, smul_eq_mul, ← show w = clockDensity p hk from rfl]
      <;> field_simp [(hwp (θ t)).ne']
    have hx := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := v t)).comp_hasDerivAt t hv
    have hy := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := v t)).comp_hasDerivAt t hv
    convert (hx.exp.const_mul (equilibrium p).1).prodMk (hy.exp.const_mul (equilibrium p).2) using 1
    · rfl
    · ext <;> dsimp [field, u, population, equilibrium] <;> field_simp [p.hβ.ne', p.hδ.ne']
      ring
  · intro t
    simp [u,v,logCurve,hper t,hr (θ t)]
  · change range ((population p ∘ logCurve p hk) ∘ θ) = _
    rw [hsur.range_comp, curve_range]
    simp [k]


private theorem trajectory_unique {u v : ℝ → Plane} (hu : IsTrajectory (field p) u)
    (hv : IsTrajectory (field p) v) (h0 : u 0 = v 0) : u = v := by
  have hc : ContDiff ℝ 1 (field p) := by unfold field; fun_prop
  have hclosed : IsClosed {t | u t = v t} := isClosed_eq
    (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
  have hopen : IsOpen {t | u t = v t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change u t = v t at ht
    obtain ⟨K,S,hS,hL⟩ := (hc.contDiffAt (x := u t)).exists_lipschitzOnWith
    apply ODE_solution_unique_of_eventually (v := fun _ => field p) (s := fun _ => S) (.of_forall fun _ => hL)
    · filter_upwards [(hu t).continuousAt.preimage_mem_nhds hS] with s hs using ⟨hu s, hs⟩
    · filter_upwards [(hv t).continuousAt.preimage_mem_nhds (show S ∈ 𝓝 (v t) from ht ▸ hS)] with s hs using ⟨hv s, hs⟩
    · exact ht
  have h := (show IsClopen {t | u t = v t} from ⟨hclosed,hopen⟩).eq_univ ⟨0,h0⟩
  exact funext fun t => (show t ∈ {s | u s = v s} from h.symm ▸ mem_univ t)

/-- Each complete solution through a positive nonequilibrium state fills its level
and is periodic in physical time. Positivity is required only at the initial time. -/
theorem trajectory_periodic {u : ℝ → Plane} (hu : IsTrajectory (field p) u)
    (hp : u 0 ∈ quadrant) (hn : u 0 ≠ equilibrium p) :
    (∃ T > 0, Function.Periodic u T) ∧ (∃ t, u t ≠ u 0) ∧
      range u = {z ∈ quadrant | energy p z = energy p (u 0)} := by
  obtain ⟨v,hv,⟨T,hT,hper⟩,hr⟩ := level_is_periodic_orbit p (strict_minimum p hp hn)
  obtain ⟨s,hs⟩ := hr.ge (show u 0 ∈ {z ∈ quadrant | energy p z = energy p (u 0)} from ⟨hp,rfl⟩)
  let v' (t : ℝ) := v (t+s)
  have hv' : IsTrajectory (field p) v' := fun t => by
    simpa [v', Function.comp_def] using (hv (t+s)).scomp t ((hasDerivAt_id t).add_const s)
  have h := trajectory_unique p hu hv' (by simpa [v'] using hs.symm)
  have hnc : ∃ t, u t ≠ u 0 := by
    by_contra! he
    have hd := hu 0
    have heq : u = fun _ => u 0 := funext he
    have hc : HasDerivAt u 0 0 := heq.symm ▸ hasDerivAt_const 0 (u 0)
    exact hn ((field_eq_zero_iff p hp).mp (hd.unique hc))
  refine ⟨⟨T,hT,fun t => by rw [h]; simpa [v', add_right_comm t T s] using hper (t+s)⟩, hnc, ?_⟩
  calc
    range u = range v' := congrArg range h
    _ = range v := (show Function.Surjective (fun t : ℝ => t + s) from fun b => ⟨b-s, sub_add_cancel _ _⟩).range_comp v
    _ = _ := hr

end
end FormalChem.Dynamics.LotkaVolterra
