import ChemPaperLib.Thermodynamics.LegendreStability
import ChemPaperLib.MaterialsAndSolidState.AvramiKinetics

/-!
# Homogeneous nucleation of a spherical nucleus

The bulk driving force is the positive free-energy gain per unit volume.
The surface tension and kinetic prefactor are constant. In the Turnbull
approximation the driving force is proportional to undercooling.

Reference: K. F. Kelton and A. L. Greer, *Nucleation in Condensed Matter*
(2010), Ch. 2.
-/

namespace ChemPaperLib.MaterialsAndSolidState.ClassicalNucleation

open Set Filter Real
open scoped Topology
open ChemPaperLib.Thermodynamics.LegendreStability
open ChemPaperLib.MaterialsAndSolidState.AvramiKinetics

noncomputable section

def formationEnergy (γ g r : ℝ) : ℝ := 4 * π * r^2 * γ - (4 / 3) * π * r^3 * g

def criticalRadius (γ g : ℝ) : ℝ := 2 * γ / g

def barrier (γ g : ℝ) : ℝ := 16 * π * γ^3 / (3 * g^2)

theorem formationEnergy_hasDerivAt (γ g r : ℝ) :
    HasDerivAt (formationEnergy γ g) (8 * π * r * γ - 4 * π * r^2 * g) r := by
  apply ((((hasDerivAt_pow 2 r).const_mul (4 * π)).mul_const γ).sub
    (((hasDerivAt_pow 3 r).const_mul (4 / 3 * π)).mul_const g)).congr_deriv
  ring

theorem formationEnergy_deriv (γ g r : ℝ) :
    deriv (formationEnergy γ g) r = 4 * π * r * (2 * γ - r * g) := by
  rw [(formationEnergy_hasDerivAt ..).deriv]
  ring

theorem formationEnergy_second (γ g r : ℝ) :
    HasDerivAt (deriv (formationEnergy γ g)) (8 * π * γ - 8 * π * r * g) r := by
  rw [show deriv (formationEnergy γ g) = _ from funext fun x =>
    (formationEnergy_hasDerivAt γ g x).deriv]
  apply ((((hasDerivAt_id r).const_mul (8 * π)).mul_const γ).sub
    (((hasDerivAt_pow 2 r).const_mul (4 * π)).mul_const g)).congr_deriv
  dsimp
  ring

theorem criticalRadius_pos {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) : 0 < criticalRadius γ g :=
  div_pos (mul_pos (by norm_num) hγ) hg

theorem positive_critical_iff {γ g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    deriv (formationEnergy γ g) r = 0 ↔ r = criticalRadius γ g := by
  rw [formationEnergy_deriv, mul_eq_zero, or_iff_right (by positivity : 4 * π * r ≠ 0),
    sub_eq_zero, criticalRadius, eq_div_iff hg.ne', eq_comm]

theorem critical_curvature {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) :
    deriv (deriv (formationEnergy γ g)) (criticalRadius γ g) = -(8 * π * γ) ∧
    deriv (deriv (formationEnergy γ g)) (criticalRadius γ g) < 0 := by
  rw [(formationEnergy_second ..).deriv, criticalRadius]
  have heq : 8 * π * γ - 8 * π * (2 * γ / g) * g = -(8 * π * γ) := by
    field_simp
    ring
  rw [heq]
  exact ⟨rfl, neg_lt_zero.mpr (by positivity)⟩

theorem formationEnergy_strictMonoOn {γ g : ℝ} (hg : 0 < g) :
    StrictMonoOn (formationEnergy γ g) (Icc 0 (criticalRadius γ g)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun r _ => (formationEnergy_hasDerivAt γ g r).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro r ⟨hr, hlt⟩
  rw [formationEnergy_deriv]
  exact mul_pos (by positivity) (sub_pos.mpr ((lt_div_iff₀ hg).mp hlt))

theorem formationEnergy_strictAntiOn {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) :
    StrictAntiOn (formationEnergy γ g) (Ici (criticalRadius γ g)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun r _ => (formationEnergy_hasDerivAt γ g r).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro r hlt
  have hr := (criticalRadius_pos hγ hg).trans hlt
  rw [formationEnergy_deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ((div_lt_iff₀ hg).mp hlt))

theorem critical_strict_global_max {γ g r : ℝ} (hγ : 0 < γ) (hg : 0 < g)
    (hr : 0 ≤ r) (hne : r ≠ criticalRadius γ g) :
    formationEnergy γ g r < formationEnergy γ g (criticalRadius γ g) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact formationEnergy_strictMonoOn hg ⟨hr, h.le⟩ ⟨(criticalRadius_pos hγ hg).le, le_rfl⟩ h
  · exact formationEnergy_strictAntiOn hγ hg (show criticalRadius γ g ≤ _ from le_rfl) h.le h

theorem critical_strict_local_max {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) :
    ∀ᶠ r in 𝓝[≠] (criticalRadius γ g),
      formationEnergy γ g r < formationEnergy γ g (criticalRadius γ g) := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (criticalRadius_pos hγ hg))] with r hne hr
  exact critical_strict_global_max hγ hg hr.le hne

theorem growth_threshold {γ g : ℝ} (hg : 0 < g) :
    3 * γ / g = (3 / 2) * criticalRadius γ g ∧
    ∀ r > 0, formationEnergy γ g r < 0 ↔ 3 * γ / g < r := by
  refine ⟨by unfold criticalRadius; ring, ?_⟩
  intro r hr
  have hfac : formationEnergy γ g r = (4 / 3 * π * r^2) * (3 * γ - r * g) := by
    unfold formationEnergy
    ring
  have hpos : 0 < 4 / 3 * π * r^2 := by positivity
  rw [hfac, div_lt_iff₀ hg]
  exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hpos.le),
    fun h => mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

theorem barrier_at_critical {γ g : ℝ} (hg : 0 < g) :
    formationEnergy γ g (criticalRadius γ g) = barrier γ g ∧
    barrier γ g = (1 / 3) * (4 * π * (criticalRadius γ g)^2 * γ) := by
  unfold formationEnergy criticalRadius barrier
  constructor <;> field_simp <;> ring

/-- Along the radius coordinate, the Legendre conjugate force has positive slope
at the stationary nucleus, opposite to the decreasing force on a stable branch. -/
theorem critical_force_instability {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) :
    pressure (formationEnergy γ g) (criticalRadius γ g) = 0 ∧
    0 < deriv (pressure (formationEnergy γ g)) (criticalRadius γ g) := by
  unfold pressure
  rw [((positive_critical_iff hg (criticalRadius_pos hγ hg)).mpr rfl), neg_zero]
  change 0 = 0 ∧ 0 < deriv (-deriv (formationEnergy γ g)) (criticalRadius γ g)
  rw [(formationEnergy_second γ g (criticalRadius γ g)).neg.deriv]
  have hn := (critical_curvature hγ hg).2
  rw [(formationEnergy_second ..).deriv] at hn
  exact ⟨rfl, neg_pos.mpr hn⟩

/-- The radial force increases throughout the negative-curvature branch.
Apply the Legendre stability theorem to the sign-reversed energy. -/
theorem negative_curvature_force_strictMonoOn {γ g : ℝ} (hg : 0 < g) :
    StrictMonoOn (pressure (formationEnergy γ g)) (Ioi (γ / g)) := by
  have hreg : ContDiffOn ℝ 2 (-(formationEnergy γ g)) (Ioi (γ / g)) := by
    apply ContDiffOn.neg
    unfold formationEnergy
    fun_prop
  have hanti := pressure_strictAntiOn isOpen_Ioi (convex_Ioi _) hreg (by
    intro r hr
    have hrg := (div_lt_iff₀ hg).mp hr
    rw [show deriv (-(formationEnergy γ g)) = -(deriv (formationEnergy γ g)) from deriv.neg',
      deriv.neg, (formationEnergy_second ..).deriv]
    have h : 0 < (8 * π) * (r * g - γ) := mul_pos (by positivity) (sub_pos.mpr hrg)
    linarith only [h])
  intro a ha b hb hab
  have h := hanti ha hb hab
  simp only [pressure, deriv.neg, neg_neg] at h
  exact neg_lt_neg h

theorem criticalRadius_force_hasDerivAt {γ g : ℝ} (hg : 0 < g) :
    HasDerivAt (criticalRadius γ) (-(2 * γ) / g^2) g := by
  apply ((hasDerivAt_const g (2 * γ)).div (hasDerivAt_id g) hg.ne').congr_deriv
  simp

theorem barrier_force_hasDerivAt {γ g : ℝ} (hg : 0 < g) :
    HasDerivAt (barrier γ) (-(32 * π * γ^3) / (3 * g^3)) g := by
  apply ((hasDerivAt_const g _).div ((hasDerivAt_pow 2 g).const_mul 3)
    (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  ring

theorem force_dependence {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (criticalRadius γ) (Ioi 0) ∧ StrictAntiOn (barrier γ) (Ioi 0) := by
  have hr {g : ℝ} (hg : 0 < g) := criticalRadius_force_hasDerivAt (γ := γ) hg
  have hb {g : ℝ} (hg : 0 < g) := barrier_force_hasDerivAt (γ := γ) hg
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun g hg => (hr hg).continuousAt.continuousWithinAt)
    intro g hg
    have hpos : 0 < g := interior_subset hg
    rw [(hr hpos).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun g hg => (hb hg).continuousAt.continuousWithinAt)
    intro g hg
    have hpos : 0 < g := interior_subset hg
    rw [(hb hpos).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

theorem surface_dependence {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (fun γ => criticalRadius γ g) (Ioi 0) ∧
    StrictMonoOn (fun γ => barrier γ g) (Ioi 0) := by
  constructor
  · intro a _ b _ hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by norm_num)) hg
  · intro a ha b _ hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hab ha.le (by decide : 3 ≠ 0)) (by positivity)) (by positivity)

def drivingForce (latent melting undercooling : ℝ) : ℝ := latent * undercooling / melting

theorem turnbull_scaling (γ latent melting u : ℝ) :
    criticalRadius γ (drivingForce latent melting u) = 2 * γ * melting / (latent * u) ∧
    barrier γ (drivingForce latent melting u) =
      16 * π * γ^3 * melting^2 / (3 * latent^2 * u^2) := by
  unfold criticalRadius barrier drivingForce
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow, ← inv_pow]
  constructor <;> ring

/-- Steady-state rate with thermal energy θ = k_B T. -/
def steadyRate (prefactor γ θ g : ℝ) : ℝ := prefactor * exp (-(barrier γ g) / θ)

theorem steadyRate_strictMonoOn {prefactor γ θ : ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hθ : 0 < θ) :
    StrictMonoOn (steadyRate prefactor γ θ) (Ioi 0) := by
  intro a ha b hb hab
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (div_lt_div_of_pos_right
    (neg_lt_neg ((force_dependence hγ).2 ha hb hab)) hθ)) hp

theorem fixedThermal_undercooling_strictMonoOn {prefactor γ θ latent melting : ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hθ : 0 < θ) (hL : 0 < latent) (hM : 0 < melting) :
    StrictMonoOn (fun u => steadyRate prefactor γ θ (drivingForce latent melting u)) (Ioi 0) := by
  intro a ha b hb hab
  exact steadyRate_strictMonoOn hp hγ hθ (div_pos (mul_pos hL ha) hM)
    (div_pos (mul_pos hL hb) hM) (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hL) hM)

/-- The fixed-thermal rate decays faster than exp(-a/u) for every a, as u → 0⁺.
Taking a = 0 gives the ordinary zero limit. -/
theorem fixedThermal_superexponential {γ θ latent melting : ℝ} (prefactor a : ℝ)
    (hγ : 0 < γ) (hθ : 0 < θ) (hL : 0 < latent) (hM : 0 < melting) :
    Tendsto (fun u => steadyRate prefactor γ θ (drivingForce latent melting u) / exp (-a / u))
      (𝓝[>] 0) (𝓝 0) := by
  let C := 16 * π * γ^3 * melting^2 / (3 * latent^2 * θ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim : Tendsto (fun u : ℝ => C - a * u) (𝓝[>] 0) (𝓝 C) := by
    have h : ContinuousAt (fun u : ℝ => C - a * u) 0 := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0)).tendsto
  have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have htop := hlim.pos_mul_atTop hC (hinv.atTop_mul_atTop₀ hinv)
  have hzero := (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).const_mul prefactor
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [mul_zero] using hzero).congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  dsimp [Function.comp_def, steadyRate]
  rw [(turnbull_scaling ..).2, mul_div_assoc, ← exp_sub]
  congr 2
  dsimp [C]
  field_simp
  ring

theorem fixedThermal_tendsto_zero {γ θ latent melting : ℝ} (prefactor : ℝ)
    (hγ : 0 < γ) (hθ : 0 < θ) (hL : 0 < latent) (hM : 0 < melting) :
    Tendsto (fun u => steadyRate prefactor γ θ (drivingForce latent melting u)) (𝓝[>] 0) (𝓝 0) := by
  simpa using fixedThermal_superexponential prefactor 0 hγ hθ hL hM

/-- Temperature-dependent thermal energy; u is the undercooling. -/
def undercooledRate (prefactor γ k latent melting u : ℝ) : ℝ :=
  steadyRate prefactor γ (k * (melting - u)) (drivingForce latent melting u)

private def denominator (melting u : ℝ) : ℝ := u^2 * (melting - u)

private theorem denominator_hasDerivAt (melting u : ℝ) :
    HasDerivAt (denominator melting) (u * (2 * melting - 3 * u)) u := by
  apply ((hasDerivAt_pow 2 u).mul ((hasDerivAt_id u).const_sub melting)).congr_deriv
  dsimp
  ring

private theorem rate_lt_of_denominator_lt {prefactor γ k latent melting a b : ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hk : 0 < k) (hL : 0 < latent) (hM : 0 < melting)
    (ha : a ∈ Ioo 0 melting) (hb : b ∈ Ioo 0 melting)
    (hab : denominator melting a < denominator melting b) :
    undercooledRate prefactor γ k latent melting a < undercooledRate prefactor γ k latent melting b := by
  let C := 16 * π * γ^3 * melting^2 / (3 * latent^2 * k)
  have hC : 0 < C := by dsimp [C]; positivity
  have form (u : ℝ) (hu : u ∈ Ioo 0 melting) :
      undercooledRate prefactor γ k latent melting u = prefactor * exp (-(C / denominator melting u)) := by
    unfold undercooledRate steadyRate
    rw [(turnbull_scaling ..).2]
    congr 2
    dsimp [C, denominator]
    have huz := hu.1.ne'
    have hdiff := (sub_pos.mpr hu.2).ne'
    field_simp
  rw [form a ha, form b hb]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hC
    (mul_pos (pow_pos ha.1 _) (sub_pos.mpr ha.2)) hab))) hp

/-- The peak belongs to both monotone branches, on the physical interval 0 < u < Tₘ. -/
theorem undercooledRate_nose {prefactor γ k latent melting : ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hk : 0 < k) (hL : 0 < latent) (hM : 0 < melting) :
    StrictMonoOn (undercooledRate prefactor γ k latent melting) (Ioc 0 (2 * melting / 3)) ∧
    StrictAntiOn (undercooledRate prefactor γ k latent melting) (Ico (2 * melting / 3) melting) := by
  have hcont := fun (u : ℝ) => (denominator_hasDerivAt melting u).continuousAt
  have hleft : StrictMonoOn (denominator melting) (Icc 0 (2 * melting / 3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun u _ => (hcont u).continuousWithinAt)
    rw [interior_Icc]
    intro u ⟨hu, h⟩
    rw [(denominator_hasDerivAt ..).deriv]
    exact mul_pos hu (by linarith)
  have hright : StrictAntiOn (denominator melting) (Ici (2 * melting / 3)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun u _ => (hcont u).continuousWithinAt)
    rw [interior_Ici]
    intro u (hu : 2 * melting / 3 < u)
    rw [(denominator_hasDerivAt ..).deriv]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  constructor
  · intro a ha b hb hab
    exact rate_lt_of_denominator_lt hp hγ hk hL hM ⟨ha.1, by linarith [ha.2]⟩
      ⟨hb.1, by linarith [hb.2]⟩ (hleft ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab)
  · intro a ha b hb hab
    exact rate_lt_of_denominator_lt hp hγ hk hL hM ⟨by linarith [hb.1], hb.2⟩
      ⟨by linarith [ha.1], ha.2⟩ (hright ha.1 hb.1 hab)

theorem undercooledRate_unique_max {prefactor γ k latent melting u : ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hk : 0 < k) (hL : 0 < latent) (hM : 0 < melting)
    (hu : u ∈ Ioo 0 melting) (hne : u ≠ 2 * melting / 3) :
    undercooledRate prefactor γ k latent melting u <
      undercooledRate prefactor γ k latent melting (2 * melting / 3) ∧
    melting - 2 * melting / 3 = melting / 3 := by
  refine ⟨?_, by ring⟩
  obtain ⟨hl, hr⟩ := undercooledRate_nose hp hγ hk hL hM
  rcases lt_or_gt_of_ne hne with h | h
  · exact hl ⟨hu.1, h.le⟩ ⟨by positivity, le_rfl⟩ h
  · exact hr ⟨le_rfl, by linarith⟩ ⟨h.le, hu.2⟩ h

/-- At fixed thermal energy and growth speed, compare two JMAK solutions
driven by the CNT rates. The faster solution has transformed more at every
positive time and reaches one half strictly earlier. -/
theorem avrami_acceleration {d : ℕ} {prefactor γ θ a b c v : ℝ} {X Y : ℝ → ℝ}
    (hp : 0 < prefactor) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) (hab : a < b)
    (hX : ModelAssumptions d (steadyRate prefactor γ θ a) c v X)
    (hY : ModelAssumptions d (steadyRate prefactor γ θ b) c v Y) :
    (∀ t > 0, X t < Y t) ∧
    ∃ tx ty : ℝ, 0 < ty ∧ ty < tx ∧ X tx = 1 / 2 ∧ Y ty = 1 / 2 := by
  let ka := rateConstant d (steadyRate prefactor γ θ a) c v
  let kb := rateConstant d (steadyRate prefactor γ θ b) c v
  let n : ℝ := d + 1
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨hka, hx, _⟩ := modelAssumptions_bridge hX
  obtain ⟨hkb, hy, _⟩ := modelAssumptions_bridge hY
  have hk : ka < kb := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (steadyRate_strictMonoOn hp hγ hθ ha (ha.trans hab) hab)
      hX.shape_pos) (pow_pos hX.speed_pos d)) hn
  constructor
  · intro t ht
    rw [hx ht.le, hy ht.le]
    exact sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hk
      (rpow_pos_of_pos ht n)))) 1
  · have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hta : 0 < halfTime ka n := rpow_pos_of_pos (div_pos hlog hka) _
    have htb : 0 < halfTime kb n := rpow_pos_of_pos (div_pos hlog hkb) _
    refine ⟨halfTime ka n, halfTime kb n, htb, rpow_lt_rpow (div_pos hlog hkb).le
      (div_lt_div_of_pos_left hlog hka hk) (inv_pos.mpr hn), ?_, ?_⟩
    · rw [hx hta.le]
      exact (fraction_eq_half_iff hka hn hta.le).mpr rfl
    · rw [hy htb.le]
      exact (fraction_eq_half_iff hkb hn htb.le).mpr rfl

end

end ChemPaperLib.MaterialsAndSolidState.ClassicalNucleation
