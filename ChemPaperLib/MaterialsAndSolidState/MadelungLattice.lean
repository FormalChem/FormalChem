import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.NormNum.RealSqrt
import ChemPaperLib.MaterialsAndSolidState.BornLandeLattice

/-!
# Madelung sums of point charges

Distances are measured from a reference ion. Its charge is the unit of relative
charge, and its nearest-neighbour distance is the unit of length. The Coulomb
energy uses the SI convention of Kittel, *Introduction to Solid State Physics*,
8th ed., ch. 3. In the chain, limits refer to specified sequences of finite sums.

Scope note: Expanding face-, edge-, and corner-weighted neutral Evjen cubes are known
in the literature to converge to the NaCl Madelung constant M ≈ 1.74756, while unweighted
spherical truncations diverge (Borwein, Borwein & Taylor, 1985, doi:10.1063/1.526675).
Those infinite-volume 3D convergence/divergence results are literature context and are
not formalized here; this module formalizes the first two finite neutral Evjen cubes,
first-shell charge, absolute divergence of unweighted NaCl sums, and 1D chain limits.
-/

namespace ChemPaperLib.MaterialsAndSolidState.MadelungLattice

noncomputable section

open Finset Filter
open scoped Topology
open ChemPaperLib.MaterialsAndSolidState.BornLandeLattice

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The centre has relative charge +1. Each listed site is a distinct neighbour,
with charge ratio qᵢ/q₀. The minimum occupied radius is attained. -/
structure Cluster (n : ℕ) where
  site : Fin n → Space
  charge : Fin n → ℝ
  spacing : ℝ
  spacing_pos : 0 < spacing
  distinct : Function.Injective site
  lower : ∀ i, spacing ≤ ‖site i‖
  attained : ∃ i, ‖site i‖ = spacing
  neutral : 1 + ∑ i, charge i = 0

variable {n m : ℕ}

def madelung (c : Cluster n) : ℝ :=
  ∑ i, -c.charge i / (‖c.site i‖ / c.spacing)

/-- A uniform change of all physical lengths. -/
def dilate (c : Cluster n) (s : ℝ) (hs : 0 < s) : Cluster n where
  site i := s • c.site i
  charge := c.charge
  spacing := s * c.spacing
  spacing_pos := mul_pos hs c.spacing_pos
  distinct := fun i j h => c.distinct ((smul_right_injective _ hs.ne') h)
  lower i := by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hs] using
                  mul_le_mul_of_nonneg_left (c.lower i) hs.le
  attained := by
    obtain ⟨i, hi⟩ := c.attained
    exact ⟨i, by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hi]⟩
  neutral := c.neutral

def orient (c : Cluster n) (O : Space ≃ₗᵢ[ℝ] Space) : Cluster n where
  site i := O (c.site i)
  charge := c.charge
  spacing := c.spacing
  spacing_pos := c.spacing_pos
  distinct := O.injective.comp c.distinct
  lower i := by simpa using c.lower i
  attained := by simpa using c.attained
  neutral := c.neutral

theorem madelung_dilate (c : Cluster n) {s : ℝ} (hs : 0 < s) :
    madelung (dilate c s hs) = madelung c := by
  simp [madelung, dilate, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_div_mul_left _ _ hs.ne']

theorem madelung_orient (c : Cluster n) (O : Space ≃ₗᵢ[ℝ] Space) :
    madelung (orient c O) = madelung c := by simp [madelung, orient]

theorem madelung_eq_of_coordination (a : Cluster n) (b : Cluster m) (e : Fin n ≃ Fin m)
    (hq : ∀ i, a.charge i = b.charge (e i))
    (hr : ∀ i, ‖a.site i‖ / a.spacing = ‖b.site (e i)‖ / b.spacing) :
    madelung a = madelung b :=
  Finset.sum_equiv e (by simp) (by intro i _; rw [hq, hr])

/-- Sum the individual Born–Landé Coulomb terms at their physical radii.
Setting the repulsion coefficient to zero isolates the electrostatic energy. -/
def coulombEnergy (c : Cluster n) (z e eps : ℝ) : ℝ :=
  ∑ i, potential (coulombCoefficient (-c.charge i) z e eps) 0 1 ‖c.site i‖

theorem coulombEnergy_eq (c : Cluster n) (z e eps : ℝ) :
    coulombEnergy c z e eps =
      -(madelung c * z ^ 2 * e ^ 2) / (4 * Real.pi * eps * c.spacing) := by
  simp only [coulombEnergy, madelung, potential, coulombCoefficient, zero_div, add_zero]
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_inv_rev, inv_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring_nf
  field_simp [c.spacing_pos.ne']

theorem coulombEnergy_dilate (c : Cluster n) {s : ℝ} (hs : 0 < s) (z e eps : ℝ) :
    coulombEnergy (dilate c s hs) z e eps = coulombEnergy c z e eps / s := by
  rw [coulombEnergy_eq, coulombEnergy_eq, madelung_dilate]
  simp only [dilate, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Born–Landé energy per ion pair at nearest-neighbour distance `r`: the
Madelung–Coulomb attraction with coefficient `A = M z² e²/(4πε₀)` and a fitted
inverse-power repulsion `B/rⁿ`. -/
def latticeEnergy (M z e eps B n : ℝ) : ℝ → ℝ :=
  potential (coulombCoefficient M z e eps) B n

theorem latticeEnergy_eq (M z e eps B n r : ℝ) :
    latticeEnergy M z e eps B n r =
      -(M * z ^ 2 * e ^ 2) / (4 * Real.pi * eps * r) + B / r ^ n := by
  show potential (coulombCoefficient M z e eps) B n r = _
  unfold potential coulombCoefficient
  ring

/-- Born–Landé lattice stability. With a positive Madelung constant `M`, nonzero
valence `z`, positive charge unit `e` and permittivity `eps`, positive repulsion
`B` and Born exponent `n > 1`, the equilibrium spacing `r₀` is the unique
stationary point and the strict global minimum of `latticeEnergy`, the minimum
energy obeys the Born–Landé formula `U(r₀) = -M z² e²/(4πε₀ r₀)·(1 - 1/n)`, the
energy is strictly convex there, and the rocksalt bulk modulus is positive. -/
theorem bornLande_lattice_analysis {M z e eps B n : ℝ}
    (hM : 0 < M) (hz : z ≠ 0) (he : 0 < e) (heps : 0 < eps) (hB : 0 < B) (hn : 1 < n) :
    0 < equilibriumSpacing (coulombCoefficient M z e eps) B n ∧
      (∀ r > 0, deriv (latticeEnergy M z e eps B n) r = 0 ↔
        r = equilibriumSpacing (coulombCoefficient M z e eps) B n) ∧
      (∀ r > 0, r ≠ equilibriumSpacing (coulombCoefficient M z e eps) B n →
        latticeEnergy M z e eps B n (equilibriumSpacing (coulombCoefficient M z e eps) B n) <
          latticeEnergy M z e eps B n r) ∧
      latticeEnergy M z e eps B n (equilibriumSpacing (coulombCoefficient M z e eps) B n) =
        -(M * z ^ 2 * e ^ 2) /
            (4 * Real.pi * eps * equilibriumSpacing (coulombCoefficient M z e eps) B n) *
          (1 - 1 / n) ∧
      0 < deriv (deriv (latticeEnergy M z e eps B n))
          (equilibriumSpacing (coulombCoefficient M z e eps) B n) ∧
      0 < bulkModulus (coulombCoefficient M z e eps) B n 2
          (equilibriumSpacing (coulombCoefficient M z e eps) B n) := by
  have hA : 0 < coulombCoefficient M z e eps := div_pos
    (mul_pos (mul_pos hM (sq_pos_of_ne_zero hz)) (pow_pos he _))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) heps)
  refine ⟨equilibriumSpacing_pos hA hB hn,
    fun r hr => stationary_iff_eq_equilibrium hA hB hn hr,
    fun r hr hne => equilibrium_strict_global_min hA hB hn hr hne, ?_,
    equilibrium_curvature_pos hA hB hn,
    equilibrium_bulkModulus_pos hA hB hn (by norm_num : (0 : ℝ) < 2)⟩
  simp only [latticeEnergy]
  rw [equilibrium_energy hA hB hn]
  unfold coulombCoefficient
  ring

/-- Each radius n+1 occurs twice on the alternating chain, once on each side. -/
def chainSum (N : ℕ) : ℝ := 2 * ∑ k ∈ range N, (-1 : ℝ) ^ k / (k + 1)

/-- Signed contribution at an integer site with qⱼ = (−1)ʲ.
The central term vanishes by the convention for division at zero. -/
def chainTerm (j : ℤ) : ℝ := -((-1 : ℝ) ^ j) / (j.natAbs : ℝ)

private theorem chainTerm_ofNat (k : ℕ) :
    chainTerm (k : ℤ) = -((-1 : ℝ) ^ k) / (k : ℝ) := by
  simp [chainTerm]

private theorem chainTerm_neg_ofNat (k : ℕ) :
    chainTerm (-(k : ℤ)) = -((-1 : ℝ) ^ k) / (k : ℝ) := by
  have hinv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]; norm_num
  simp [chainTerm, zpow_neg, hinv]

theorem chainSum_eq_symmetric_interval (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), chainTerm j = chainSum N := by
  induction N with
  | zero => simp [chainSum, chainTerm]
  | succ N ih =>
    have hset : Finset.Icc (-(↑(N+1) : ℤ)) (↑(N+1) : ℤ) =
        insert (-(↑(N+1) : ℤ)) (insert (↑(N+1) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hp : (↑(N+1) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp [Finset.mem_Icc]
    have hm : -(↑(N+1) : ℤ) ∉ insert (↑(N+1) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hm, Finset.sum_insert hp, ih, chainTerm_ofNat,
      chainTerm_neg_ofNat]
    simp only [chainSum, Finset.sum_range_succ]
    push_cast
    ring

private theorem paired_chain (N : ℕ) :
    (∑ k ∈ range (2*N), (-1 : ℝ)^k / (k+1)) =
      (harmonic (2*N) : ℝ) - (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [harmonic_succ, pow_succ, pow_mul]
    push_cast
    norm_num
    field_simp
    ring

private theorem double_atTop : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id

private theorem harmonic_double_difference :
    Tendsto (fun N : ℕ => (harmonic (2*N) : ℝ) - (harmonic N : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have h := ((Real.tendsto_harmonic_sub_log.comp double_atTop).sub
    Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
  simp only [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  dsimp
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast hk)]
  ring

theorem chainSum_tendsto : Tendsto chainSum atTop (𝓝 (2 * Real.log 2)) := by
  obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun N => ∑ k ∈ range N, (-1 : ℝ)^k / (k+1))
      atTop (𝓝 a) := by
    simp only [div_eq_mul_inv]
    apply Antitone.tendsto_alternating_series_of_tendsto_zero (f := fun k : ℕ => ((k : ℝ) + 1)⁻¹)
    · exact antitone_iff_forall_lt.mpr fun _ _ _ => by gcongr
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hEven := ha.comp double_atTop
  simp only [Function.comp_def, paired_chain] at hEven
  rw [tendsto_nhds_unique hEven harmonic_double_difference] at ha
  exact ha.const_mul 2

theorem chain_limit_bounds : 1.38 < 2 * Real.log 2 ∧ 2 * Real.log 2 < 1.39 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem chain_limit_pos : 0 < 2 * Real.log 2 := by linarith [chain_limit_bounds.1]

theorem chain_absolute_diverges :
    Tendsto (fun N => ∑ k ∈ range N, |2 * ((-1 : ℝ)^k / (k+1))|) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)
  have hpos (k : ℕ) : |(k : ℝ)+1| = k+1 := abs_of_pos (by positivity)
  simpa [Finset.mul_sum, abs_mul, abs_div, abs_pow, hpos] using h

/-- Each block takes one odd radius and two even radii, in increasing order
within each sign. Both sides of the chain contribute at every selected radius. -/
def unbalancedChain (N : ℕ) : ℝ :=
  2 * ∑ k ∈ range N, (1 / (2*(k : ℝ)+1) - 1 / (4*k+2) - 1 / (4*k+4))

theorem unbalancedChain_tendsto :
    Tendsto unbalancedChain atTop (𝓝 (Real.log 2)) ∧ Real.log 2 ≠ 2 * Real.log 2 := by
  refine ⟨?_, by linarith [chain_limit_pos]⟩
  apply harmonic_double_difference.congr
  intro N
  rw [← paired_chain]
  induction N with
  | zero => simp [unbalancedChain]
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [unbalancedChain, Finset.sum_range_succ, pow_succ, pow_mul, mul_add]
    push_cast
    norm_num
    field_simp
    ring

abbrev Site := ℤ × ℤ × ℤ

def radiusSq (v : Site) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- Physical Euclidean length, in lattice units. -/
def radius (v : Site) : ℝ := Real.sqrt (radiusSq v : ℝ)

private theorem axis_diverges (r : Site → ℝ)
    (axis : ∀ k : ℕ, r (k, 0, 0) = k) :
    ¬ Summable (fun v : Site => if v = 0 then 0 else 1 / r v) := by
  intro h
  have inj : Function.Injective (fun k : ℕ => ((k : ℤ), 0, 0) : ℕ → Site) := by
    intro a b hab
    have hcast : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
    exact_mod_cast hcast
  apply Real.not_summable_one_div_natCast
  apply (h.comp_injective inj).congr
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simp [axis, hk]

theorem nacl_absolute_diverges :
    ¬ Summable (fun v : Site => if v = 0 then 0 else 1 / radius v) := by
  apply axis_diverges
  intro k
  simp [radius, radiusSq, Real.sqrt_sq]

/-- The same harmonic axis also handles Lean's default product (maximum) norm. -/
theorem product_norm_absolute_diverges :
    ¬ Summable (fun v : Site => if v = 0 then 0 else 1 / ‖v‖) := by
  apply axis_diverges
  intro k
  simp

def cube (b : ℕ) : Finset Site :=
  let side := Finset.Icc (-(b : ℤ)) (b : ℤ)
  side ×ˢ (side ×ˢ side)

def naclCharge (v : Site) : ℝ :=
  if (v.1 + v.2.1 + v.2.2) % 2 = 0 then 1 else -1

def boundaryWeight (b : ℕ) (x : ℤ) : ℝ := if x.natAbs = b then 1/2 else 1

def evjenWeight (b : ℕ) (v : Site) : ℝ :=
  boundaryWeight b v.1 * boundaryWeight b v.2.1 * boundaryWeight b v.2.2

/-- Signed weighted sum against any radial kernel indexed by squared distance. -/
def evjenSum (b : ℕ) (K : ℤ → ℝ) : ℝ :=
  ∑ v ∈ cube b, evjenWeight b v * naclCharge v * K (radiusSq v)

def evjenCharge (b : ℕ) : ℝ := evjenSum b (fun _ => 1)

/-- The inverse radius at the origin is zero in Lean, omitting self-interaction. -/
def evjenMadelung (b : ℕ) : ℝ := -evjenSum b (fun r => (Real.sqrt (r : ℝ))⁻¹)

private theorem side_one : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
private theorem side_two : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide

private theorem first_cube_shells (K : ℤ → ℝ) :
    evjenSum 1 K = K 0 - 3*K 1 + 3*K 2 - K 3 := by
  norm_num [evjenSum, cube, side_one, Finset.sum_product, evjenWeight, boundaryWeight,
    naclCharge, radiusSq]
  ring

private theorem second_cube_shells (K : ℤ → ℝ) :
    evjenSum 2 K = K 0 - 6*K 1 + 12*K 2 - 8*K 3 + 3*K 4 - 12*K 5 +
      12*K 6 + 3*K 8 - 6*K 9 + K 12 := by
  norm_num [evjenSum, cube, side_two, Finset.sum_product, evjenWeight, boundaryWeight,
    naclCharge, radiusSq]
  ring

theorem first_cube_neutral : evjenCharge 1 = 0 := by
  norm_num [evjenCharge, first_cube_shells]

theorem second_cube_neutral : evjenCharge 2 = 0 := by
  norm_num [evjenCharge, second_cube_shells]

theorem first_cube_value :
    evjenMadelung 1 = 3 - 3 / Real.sqrt 2 + 1 / Real.sqrt 3 := by
  norm_num [evjenMadelung, first_cube_shells, div_eq_mul_inv]
  ring

private theorem inv_sqrt_bounds (r lo hi : ℝ) (hr : 0 < r) (hh : 0 < hi)
    (hl : lo^2 < r⁻¹) (hu : r⁻¹ < hi^2) :
    lo < (Real.sqrt r)⁻¹ ∧ (Real.sqrt r)⁻¹ < hi := by
  rw [← Real.sqrt_inv]
  exact ⟨Real.lt_sqrt_of_sq_lt hl, (Real.sqrt_lt (inv_nonneg.mpr hr.le) hh.le).mpr hu⟩

theorem first_cube_bounds : 1.45 < evjenMadelung 1 ∧ evjenMadelung 1 < 1.46 := by
  rw [first_cube_value]
  simp only [div_eq_mul_inv, one_mul]
  have h2 := inv_sqrt_bounds 2 0.70710 0.70711 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := inv_sqrt_bounds 3 0.57735 0.57736 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

theorem second_cube_bounds : 1.74 < evjenMadelung 2 ∧ evjenMadelung 2 < 1.76 := by
  norm_num [evjenMadelung, second_cube_shells]
  have h2 := inv_sqrt_bounds 2 0.70710 0.70711 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := inv_sqrt_bounds 3 0.57735 0.57736 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := inv_sqrt_bounds 5 0.44721 0.44722 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := inv_sqrt_bounds 6 0.40824 0.40825 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := inv_sqrt_bounds 8 0.35355 0.35356 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := inv_sqrt_bounds 12 0.28867 0.28868 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

def firstShell : Finset Site := (cube 1).filter (fun v => radiusSq v = 1)

theorem mem_firstShell (v : Site) : v ∈ firstShell ↔ radiusSq v = 1 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  rcases v with ⟨x, y, z⟩
  change x^2 + y^2 + z^2 = 1 at h
  simp only [cube, Nat.cast_one, Finset.mem_product, Finset.mem_Icc]
  have bound (t : ℤ) (ht : t^2 ≤ 1) : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (t+1), sq_nonneg (t-1)]
  exact ⟨bound x (by nlinarith [sq_nonneg y, sq_nonneg z]),
    bound y (by nlinarith [sq_nonneg x, sq_nonneg z]),
    bound z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

theorem firstShell_charge : ∑ v ∈ firstShell, naclCharge v = -6 := by
  norm_num [firstShell, Finset.sum_filter, cube, side_one, Finset.sum_product, naclCharge, radiusSq]

theorem firstShell_non_neutral : ∑ v ∈ firstShell, naclCharge v ≠ 0 := by
  rw [firstShell_charge]
  norm_num

end
end ChemPaperLib.MaterialsAndSolidState.MadelungLattice
