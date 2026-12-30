module

public import Chemlib.AnalyticalChemistry.Chromatography
public import Mathlib.Data.Fintype.BigOperators

/-! # Plate height from a two-stage dispersion model

A solute samples a path and then a conditional displacement. Its spread within
each path comes from diffusion and film relaxation over the path residence time.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.VanDeemterDerivation

open scoped BigOperators

noncomputable section

/-- Split the squared deviation at the conditional mean. Normalization of each
conditional law makes its cross term vanish. -/
theorem finite_law_of_total_variance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (q : ι → κ → ℝ) (X : ι → κ → ℝ)
    (hq : ∀ i, ∑ j, q i j = 1) :
    let μ_cond : ι → ℝ := fun i => ∑ j, q i j * X i j
    let μ : ℝ := ∑ i, w i * μ_cond i
    let var_cond : ι → ℝ := fun i => ∑ j, q i j * (X i j - μ_cond i) ^ 2
    ∑ i, w i * (∑ j, q i j * (X i j - μ) ^ 2) =
      (∑ i, w i * (μ_cond i - μ) ^ 2) + ∑ i, w i * var_cond i := by
  intro μ_cond μ var_cond
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have centered : ∑ j, q i j * (X i j - μ_cond i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, μ_cond, sub_self]
  rw [← mul_add]
  congr 1
  calc
    _ = ∑ j, (q i j * (μ_cond i - μ) ^ 2 +
          q i j * (X i j - μ_cond i) * (2 * (μ_cond i - μ)) +
          q i j * (X i j - μ_cond i) ^ 2) := Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, hq, centered]
      simp [var_cond]

/-- Weighted ensemble of positive transport path lengths. -/
structure PathEnsemble (ι : Type*) [Fintype ι] where
  /-- Probability of each path. -/
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  /-- Length of each path. -/
  pathLength : ι → ℝ
  pathLength_pos : ∀ i, 0 < pathLength i

variable {ι : Type*} [Fintype ι]

/-- Weighted average path length. -/
def meanLength (P : PathEnsemble ι) : ℝ := ∑ i, P.weight i * P.pathLength i

/-- Mean path length is positive. -/
theorem meanLength_pos (P : PathEnsemble ι) : 0 < meanLength P := by
  have hsum : 0 < ∑ i, P.weight i := P.weight_sum ▸ zero_lt_one
  obtain ⟨i, hi, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => P.weight_nonneg i).mp hsum
  exact Finset.sum_pos' (fun j _ => mul_nonneg (P.weight_nonneg j) (P.pathLength_pos j).le)
    ⟨i, hi, mul_pos hw (P.pathLength_pos i)⟩

/-- Variance of the transport path lengths. -/
def lengthVariance (P : PathEnsemble ι) : ℝ :=
  ∑ i, P.weight i * (P.pathLength i - meanLength P) ^ 2

/-- Travel time at constant velocity. -/
def residenceTime (u L : ℝ) : ℝ := L / u

/-- Longitudinal diffusion variance over a residence time. -/
def einsteinVariance (D τ : ℝ) : ℝ := 2 * D * τ

/-- Dispersion variance due to finite relaxation. -/
def relaxationDispersionVariance (t_mt u τ : ℝ) : ℝ := 2 * t_mt * u ^ 2 * τ

/-- Film diffusion time scaled by the transfer coefficient. -/
def filmRelaxationTime (κ df Df : ℝ) : ℝ := κ * df ^ 2 / Df

/-- Dispersion variance conditional on a path length. -/
def pathConditionalVariance (D κ df Df u L : ℝ) : ℝ :=
  einsteinVariance D (residenceTime u L) +
    relaxationDispersionVariance (filmRelaxationTime κ df Df) u (residenceTime u L)

/-- Conditional dispersion laws over the path ensemble. -/
structure DispersionMixture (ι σ : Type*) [Fintype ι] [Fintype σ]
    (P : PathEnsemble ι) (D κ df Df : ℝ) where
  /-- Conditional weight of each dispersion outcome. -/
  condWeight : ℝ → ι → σ → ℝ
  condWeight_nonneg : ∀ u, 0 < u → ∀ i j, 0 ≤ condWeight u i j
  condWeight_sum : ∀ u, 0 < u → ∀ i, ∑ j, condWeight u i j = 1
  /-- Measured displacement for each path and outcome. -/
  observable : ℝ → ι → σ → ℝ
  condMean_eq : ∀ u, 0 < u → ∀ i,
    ∑ j, condWeight u i j * observable u i j = P.pathLength i
  condVar_eq : ∀ u, 0 < u → ∀ i,
    ∑ j, condWeight u i j * (observable u i j - P.pathLength i) ^ 2 =
      pathConditionalVariance D κ df Df u (P.pathLength i)

variable {σ : Type*} [Fintype σ] {P : PathEnsemble ι} {D κ df Df : ℝ}

/-- The second central moment of the observed mixture. -/
def totalVariance (M : DispersionMixture ι σ P D κ df Df) (u : ℝ) : ℝ :=
  let μ := ∑ i, P.weight i * (∑ j, M.condWeight u i j * M.observable u i j)
  ∑ i, P.weight i * (∑ j, M.condWeight u i j * (M.observable u i j - μ) ^ 2)

/-- Total dispersion variance per unit mean length. -/
def plateHeight (M : DispersionMixture ι σ P D κ df Df) (u : ℝ) : ℝ :=
  totalVariance M u / meanLength P

/-- Decomposition into within-path and between-path variance. -/
theorem totalVariance_eq_decomposition {u : ℝ} (M : DispersionMixture ι σ P D κ df Df)
    (hu : 0 < u) : totalVariance M u = lengthVariance P +
      ∑ i, P.weight i * pathConditionalVariance D κ df Df u (P.pathLength i) := by
  simpa only [totalVariance, lengthVariance, meanLength, M.condMean_eq u hu, M.condVar_eq u hu]
    using finite_law_of_total_variance P.weight (M.condWeight u) (M.observable u)
      (M.condWeight_sum u hu)

/-- The mixture yields the van Deemter equation. -/
theorem plateHeight_eq_vanDeemter {u : ℝ} (M : DispersionMixture ι σ P D κ df Df)
    (hDf : 0 < Df) (hu : 0 < u) :
    plateHeight M u = Chemlib.AnalyticalChemistry.Chromatography.vanDeemter
      (lengthVariance P / meanLength P)
      (2 * D) (2 * κ * df ^ 2 / Df) u := by
  let s := 2 * D / u + (2 * κ * df ^ 2 / Df) * u
  have perPath (i : ι) : P.weight i * pathConditionalVariance D κ df Df u (P.pathLength i) =
      (P.weight i * P.pathLength i) * s := by
    unfold pathConditionalVariance einsteinVariance relaxationDispersionVariance residenceTime
      filmRelaxationTime s
    field_simp
  rw [plateHeight, totalVariance_eq_decomposition M hu, Finset.sum_congr rfl (fun i _ => perPath i),
    ← Finset.sum_mul, ← meanLength, add_div, mul_div_cancel_left₀ _ (meanLength_pos P).ne']
  unfold Chemlib.AnalyticalChemistry.Chromatography.vanDeemter s
  ring

/-- The optimal velocity attains the minimum plate height. -/
theorem derived_plateHeight_min_attainable (M : DispersionMixture ι σ P D κ df Df)
    (hD : 0 < D) (hκ : 0 < κ) (hdf : 0 < df) (hDf : 0 < Df) :
    let A := lengthVariance P / meanLength P
    let B := 2 * D
    let C := 2 * κ * df ^ 2 / Df
    (∀ u, 0 < u → Chemlib.AnalyticalChemistry.Chromatography.hMin A B C ≤ plateHeight M u) ∧
    (∀ u, 0 < u → (plateHeight M u = Chemlib.AnalyticalChemistry.Chromatography.hMin A B C ↔
      u = Chemlib.AnalyticalChemistry.Chromatography.uOpt B C)) := by
  dsimp only
  constructor <;> intro u hu <;> rw [plateHeight_eq_vanDeemter M hDf hu]
  · exact Chemlib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter (by positivity)
      (by positivity) hu
  · exact Chemlib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff (by positivity)
      (by positivity) hu

/-- The optimal velocity lies in the physical domain and attains the bound. -/
theorem existsUnique_plateHeight_eq_hMin (M : DispersionMixture ι σ P D κ df Df)
    (hD : 0 < D) (hκ : 0 < κ) (hdf : 0 < df) (hDf : 0 < Df) :
    ∃! u, 0 < u ∧ plateHeight M u = Chemlib.AnalyticalChemistry.Chromatography.hMin
      (lengthVariance P / meanLength P) (2 * D) (2 * κ * df ^ 2 / Df) := by
  let u := Chemlib.AnalyticalChemistry.Chromatography.uOpt (2 * D) (2 * κ * df ^ 2 / Df)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have heq := (derived_plateHeight_min_attainable M hD hκ hdf hDf).2
  exact ⟨u, ⟨hu, (heq u hu).2 rfl⟩, fun v hv => (heq v hv.1).1 hv.2⟩

private theorem plateHeight_eq_of_zero_massTransfer (M : DispersionMixture ι σ P D κ df Df)
    (hDf : 0 < Df) (hzero : κ = 0 ∨ df = 0) (u : ℝ) (hu : 0 < u) :
    plateHeight M u = lengthVariance P / meanLength P + 2 * D / u := by
  rw [plateHeight_eq_vanDeemter M hDf hu]
  rcases hzero with rfl | rfl <;> simp [Chemlib.AnalyticalChemistry.Chromatography.vanDeemter]

/-- Without mass transfer the plate height decreases strictly. -/
theorem plateHeight_strictAntiOn_of_zero_massTransfer (M : DispersionMixture ι σ P D κ df Df)
    (hD : 0 < D) (hDf : 0 < Df) (hzero : κ = 0 ∨ df = 0) :
    StrictAntiOn (plateHeight M) (Set.Ioi 0) := by
  intro u hu v hv huv
  rw [plateHeight_eq_of_zero_massTransfer M hDf hzero u hu,
    plateHeight_eq_of_zero_massTransfer M hDf hzero v hv]
  exact add_lt_add_right (div_lt_div_of_pos_left (show 0 < 2 * D by positivity) hu huv) _

/-- Doubling velocity improves plate height when mass transfer vanishes. -/
theorem derived_plateHeight_strictAnti_of_zero_massTransfer {u : ℝ}
    (M : DispersionMixture ι σ P D κ df Df) (hD : 0 < D) (hDf : 0 < Df)
    (hu : 0 < u) (hzero : κ = 0 ∨ df = 0) :
    plateHeight M (2 * u) < plateHeight M u ∧
      lengthVariance P / meanLength P < plateHeight M u := by
  constructor
  · exact plateHeight_strictAntiOn_of_zero_massTransfer M hD hDf hzero hu
      (show 0 < 2 * u by positivity) (by linarith)
  · rw [plateHeight_eq_of_zero_massTransfer M hDf hzero u hu]
    exact lt_add_of_pos_right _ (by positivity)

/-- Two equiprobable paths of distinct lengths, each with symmetric conditional
observations, realize both the positive-transfer and zero-transfer regimes. -/
theorem dispersionMixture_nonempty (D κ df Df : ℝ) (hD : 0 < D) (hκ : 0 ≤ κ) (hDf : 0 < Df) :
    ∃ P : PathEnsemble Bool, P.pathLength false ≠ P.pathLength true ∧
      Nonempty (DispersionMixture Bool Bool P D κ df Df) := by
  let P : PathEnsemble Bool :=
    { weight := fun _ => 1 / 2
      weight_nonneg := by intros; norm_num
      weight_sum := by norm_num [Fintype.sum_bool]
      pathLength := fun i => if i then 2 else 1
      pathLength_pos := by intro i; cases i <;> norm_num }
  let v := fun u i => pathConditionalVariance D κ df Df u (P.pathLength i)
  have hv (u : ℝ) (hu : 0 < u) (i : Bool) : 0 ≤ v u i := by
    have _hL := P.pathLength_pos i
    dsimp only [v, pathConditionalVariance, einsteinVariance, residenceTime,
      relaxationDispersionVariance, filmRelaxationTime]
    positivity
  refine ⟨P, by norm_num [P], ⟨{
    condWeight := fun _ _ _ => 1 / 2
    condWeight_nonneg := by intros; norm_num
    condWeight_sum := by intros; norm_num [Fintype.sum_bool]
    observable := fun u i j =>
      if j then P.pathLength i + Real.sqrt (v u i) else P.pathLength i - Real.sqrt (v u i)
    condMean_eq := by intros; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring
    condVar_eq := by
      intro u hu i
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      linear_combination Real.sq_sqrt (hv u hu i) }⟩⟩

end
end FormalChem.AnalyticalChemistry.VanDeemterDerivation
