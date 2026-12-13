import ChemPaperLib.Kinetics.ArrheniusLaw

/-!
# General acid-base catalysis and solvent leveling

Activities and equilibrium constants use a common standard state. Independent
elementary channels consume the same substrate. For a homologous donor family
we model the activation energy by interpolation between a reactant-like and a
product-like barrier. This linear free-energy assumption is additional to mass
action. Temperature and the prefactor are common to the family.

For solvent leveling we hold the conjugate-base activity fixed and account for
one transferable proton, either molecular or solvated. The two channels are
proportional to the respective populations. Other catalytic channels, if
present, must be added separately. The intrinsic and apparent slopes refer to
different measurements, both with respect to the natural logarithm of Ka.

## ModelAssumptions

- **Dimensions and positivity**: `ModelAssumptions` packages a `Family` record (`prefactor`, `barrier`, `gasConstant`, `temperature`) with `prefactor_pos : 0 < family.prefactor`, `gasConstant_pos : 0 < family.gasConstant`, and `temperature_pos : 0 < family.temperature`, together with interpolation weights `reactantWeight` (`reactant_pos : 0 < reactantWeight`) and `productWeight` (`product_nonneg : 0 ≤ productWeight`), solvated-proton rate coefficient `protonCoefficient` (`proton_pos : 0 < protonCoefficient`), and fixed conjugate-base activity `conjugateBase` (`base_pos : 0 < conjugateBase`). Physically, `gasConstant` is in `J·mol⁻¹·K⁻¹`, `temperature` is in `K`, `barrier` is in `J·mol⁻¹`, `prefactor` and `protonCoefficient` carry consistent operational rate-constant units (e.g., `s⁻¹` on the chosen activity standard state), and `reactantWeight`, `productWeight`, and `conjugateBase` are dimensionless.
- **Model choices**: Combines independent parallel first-order substrate consumption channels (`lossFlux`, `observedRate_eq_background_add_buffer`, `observedRate_eq_weighted_totals`) with a homologous Brønsted linear free-energy family sharing prefactor and temperature (`Family.rate`, `Family.intrinsic`) and a two-channel solvent-leveling partition for one transferable proton at fixed conjugate-base activity (`molecularChannel`, `solvatedChannel`, `leveledRate`). Diffusion-limited proton transfer, nonlinear Marcus curvature, and competing unmodeled catalytic channels are excluded.
- **Validity window**: Controlled by the dimensionless Brønsted slope `a = productWeight / (reactantWeight + productWeight) ∈ [0, 1)` (certified in `modelAssumptions_bridge`) and logarithmic acid strength `x = Real.log Ka`; solvent leveling to specific acid catalysis holds as `x → ∞` (i.e., `Ka ≫ conjugateBase`), where `molecularChannel` vanishes (`molecularChannel_tendsto_zero`) and `leveledRate` approaches `protonCoefficient` (`leveledRate_tendsto_specific`).
- **Failure modes**: Violating `reactant_pos` (reaching `a = 1`, where `reactantWeight = 0` and `productWeight > 0`) breaks `leveledRate_tendsto_specific` and `modelAssumptions_bridge` because the molecular channel retains a nonzero limit `c * b` even though the apparent log-slope still tends to zero (`unitSlope_tendsto_residual`, `unitSlope_not_specific`), and `a > 1` causes `molecularChannel` to diverge. Dropping `prefactor_pos` or `gasConstant * temperature ≠ 0` removes the hypotheses of `bronsted_log_affine`, `intrinsic_log_hasDerivAt`, `intrinsic_slope_tendsto_zero_iff`, and `intrinsic_eq_reference_mul_exp` (where Lean's totalized `Real.log` and `x / 0 = 0` still return finite values rather than signaling domain errors), while dropping `base_pos` removes `0 < b` from both `leveledRate_tendsto_specific` (which requires `hk`, `a < 1`, and `0 < b`, allowing arbitrary real `p`) and `leveled_logSlope_tendsto_zero`, whereas dropping `proton_pos` removes `0 < p` from `leveled_logSlope_tendsto_zero` (and `modelAssumptions_bridge`). Outside `ModelAssumptions`, `buffer_partition` (for `h + K ≠ 0`), `observedRate_eq_background_add_buffer` (for `substrate ≠ 0`, `h ≠ 0`), `observedRate_eq_weighted_totals` (for `substrate ≠ 0`, `0 < h`, `∀ i ∈ s, 0 < K i`), `bronsted_slope_mem_Icc` (for `0 ≤ u`, `0 ≤ v`, `0 < u + v`), `leveledRate_of_proton_balance` (for `0 < b`), `solvatedChannel_tendsto_specific` (for any `p` and `0 < b`), and `leveled_logSlope_tendsto_zero` (which still covers the endpoint `a = 1` for `0 ≤ c`, `0 < p`, `0 < b`) remain valid.
- **Prerequisite structure**: `ModelAssumptions` (12 local fields; no parent; embeds helper structure `Family`, 4 local fields, no parent).
-/

namespace ChemPaperLib.Kinetics.AcidBaseCatalysis

noncomputable section
open Filter Topology
open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius log_arrhenius arrhenius_pos)

/-- Solve the buffer material balance and dissociation mass action together. -/
theorem buffer_partition {h K total acid base : ℝ} (hd : h + K ≠ 0)
    (hbal : acid + base = total) (heq : K * acid = h * base) :
    acid = total * h / (h + K) ∧ base = total * K / (h + K) := by
  subst total
  constructor <;> apply (eq_div_iff hd).2 <;> linarith only [heq]

/-- Substrate loss flux, with water, hydronium, hydroxide and buffer channels. -/
def lossFlux {ι : Type*} (s : Finset ι) (substrate water proton hydroxide h oh : ℝ)
    (ka kb acid base : ι → ℝ) : ℝ :=
  water * substrate + proton * h * substrate + hydroxide * oh * substrate +
    ∑ i ∈ s, (ka i * acid i * substrate + kb i * base i * substrate)

/-- The operational first-order coefficient is the loss flux per substrate. -/
theorem observedRate_eq_background_add_buffer {ι : Type*} (s : Finset ι)
    {substrate h oh Kw : ℝ} (hs : substrate ≠ 0) (hh : h ≠ 0) (hw : oh * h = Kw)
    (water proton hydroxide : ℝ) (ka kb acid base : ι → ℝ) :
    lossFlux s substrate water proton hydroxide h oh ka kb acid base / substrate =
      water + proton * h + hydroxide * (Kw / h) + ∑ i ∈ s, (ka i * acid i + kb i * base i) := by
  rw [← (eq_div_iff hh).2 hw]
  apply (div_eq_iff hs).2
  simp only [lossFlux, add_mul, Finset.sum_mul]

/-- At fixed pH, each analytical buffer total enters with its own weight. -/
theorem observedRate_eq_weighted_totals {ι : Type*} (s : Finset ι)
    {substrate h oh Kw : ℝ} (hs : substrate ≠ 0) (hh : 0 < h) (hw : oh * h = Kw)
    (water proton hydroxide : ℝ) (ka kb acid base K total : ι → ℝ)
    (hK : ∀ i ∈ s, 0 < K i) (hbal : ∀ i ∈ s, acid i + base i = total i)
    (heq : ∀ i ∈ s, K i * acid i = h * base i) :
    lossFlux s substrate water proton hydroxide h oh ka kb acid base / substrate =
      water + proton * h + hydroxide * (Kw / h) +
        ∑ i ∈ s, total i * ((ka i * h + kb i * K i) / (h + K i)) := by
  rw [observedRate_eq_background_add_buffer s hs hh.ne' hw]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨ha, hb⟩ := buffer_partition (add_pos hh (hK i hi)).ne' (hbal i hi) (heq i hi)
  rw [ha, hb]
  ring

/-- A homologous family shares an Arrhenius prefactor, reference barrier and temperature. -/
structure Family where
  prefactor : ℝ
  barrier : ℝ
  gasConstant : ℝ
  temperature : ℝ

/-- Interpolate the two endpoint activation energies at a given dissociation energy. -/
def Family.rate (f : Family) (a energy : ℝ) : ℝ :=
  arrhenius f.prefactor ((1 - a) * f.barrier + a * (f.barrier + energy))
    f.gasConstant f.temperature

/-- Along the log-Ka axis, the standard dissociation energy is -RT log Ka. -/
def Family.intrinsic (f : Family) (a x : ℝ) : ℝ :=
  f.rate a (-(f.gasConstant * f.temperature) * x)

/-- Product-like and reactant-like nonnegative weights bound the interpolation slope. -/
theorem bronsted_slope_mem_Icc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u + v) :
    v / (u + v) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg hv hs.le, (div_le_iff₀ hs).2 (by linarith)⟩

private theorem log_rate (f : Family) (hp : 0 < f.prefactor) {a energy : ℝ} :
    Real.log (f.rate a energy) = Real.log f.prefactor -
      (f.barrier + a * energy) / (f.gasConstant * f.temperature) := by
  rw [Family.rate, log_arrhenius hp]
  ring

/-- The thermodynamic equilibrium constant and the interpolated barrier give the
affine Bronsted relation, with its intercept measured at unit dissociation constant. -/
theorem bronsted_log_affine (f : Family) (hp : 0 < f.prefactor) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u + v) (energy K : ℝ)
    (hK : K = Real.exp (-(energy / (f.gasConstant * f.temperature)))) :
    let a := v / (u + v)
    a ∈ Set.Icc (0 : ℝ) 1 ∧ Real.log (f.rate a energy) = Real.log (f.rate a 0) + a * Real.log K := by
  refine ⟨bronsted_slope_mem_Icc hu hv hs, ?_⟩
  rw [hK, Real.log_exp, log_rate f hp, log_rate f hp]
  ring

private theorem log_intrinsic (f : Family) (hp : 0 < f.prefactor)
    (ht : f.gasConstant * f.temperature ≠ 0) (a x : ℝ) :
    Real.log (f.intrinsic a x) = Real.log (f.rate a 0) + a * x := by
  rw [Family.intrinsic, log_rate f hp, log_rate f hp]
  generalize hscale : f.gasConstant * f.temperature = scale at *
  field_simp [ht]
  ring

theorem intrinsic_log_hasDerivAt (f : Family) (hp : 0 < f.prefactor)
    (ht : f.gasConstant * f.temperature ≠ 0) (a x : ℝ) :
    HasDerivAt (fun y => Real.log (f.intrinsic a y)) a x := by
  simp only [log_intrinsic f hp ht]
  simpa using ((hasDerivAt_id x).const_mul a).const_add (Real.log (f.rate a 0))

/-- A single affine family can have vanishing intrinsic limiting slope only if flat. -/
theorem intrinsic_slope_tendsto_zero_iff (f : Family) (hp : 0 < f.prefactor)
    (ht : f.gasConstant * f.temperature ≠ 0) (a : ℝ) :
    Tendsto (deriv (fun x => Real.log (f.intrinsic a x))) atTop (𝓝 0) ↔ a = 0 := by
  have heq : deriv (fun x => Real.log (f.intrinsic a x)) = fun _ => a :=
    funext fun x => (intrinsic_log_hasDerivAt f hp ht a x).deriv
  rw [heq, tendsto_const_nhds_iff]

theorem intrinsic_eq_reference_mul_exp (f : Family) (hp : 0 < f.prefactor)
    (ht : f.gasConstant * f.temperature ≠ 0) (a x : ℝ) :
    f.intrinsic a x = f.rate a 0 * Real.exp (a * x) := by
  rw [← Real.exp_log (show 0 < f.intrinsic a x from arrhenius_pos hp),
    log_intrinsic f hp ht, Real.exp_add, Real.exp_log (show 0 < f.rate a 0 from arrhenius_pos hp)]

/-- Molecular channel per transferable proton at fixed conjugate-base activity b. -/
def molecularChannel (k : ℝ → ℝ) (b x : ℝ) : ℝ := k x * (b / (b + Real.exp x))

/-- Solvated-proton channel per transferable proton. -/
def solvatedChannel (p b x : ℝ) : ℝ := p * (Real.exp x / (b + Real.exp x))

def leveledRate (k : ℝ → ℝ) (p b x : ℝ) : ℝ :=
  molecularChannel k b x + solvatedChannel p b x

/-- For any proton inventory, mass action fixes the two channel weights. -/
theorem leveledRate_of_proton_balance (k : ℝ → ℝ) (p x : ℝ) {b m h total : ℝ}
    (hb : 0 < b) (hbal : m + h = total) (heq : Real.exp x * m = b * h) :
    k x * m + p * h = total * leveledRate k p b x := by
  obtain ⟨hm, hh⟩ := buffer_partition (add_pos hb (Real.exp_pos x)).ne' hbal heq
  rw [hm, hh, leveledRate, molecularChannel, solvatedChannel]
  ring

private theorem molecular_scaled (k : ℝ → ℝ) {c a : ℝ}
    (hk : ∀ x, k x = c * Real.exp (a * x)) (b x : ℝ) (hb : 0 < b) :
    molecularChannel k b x =
      c * b * Real.exp ((a - 1) * x) / (1 + b * Real.exp (-x)) := by
  rw [molecularChannel, hk, sub_mul, one_mul, Real.exp_sub, Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos x), ne_of_gt (add_pos hb (Real.exp_pos x)),
    ne_of_gt (show 0 < Real.exp x + b by positivity)]
  ring

private theorem solvated_scaled (p b x : ℝ) (hb : 0 < b) :
    solvatedChannel p b x = p / (1 + b * Real.exp (-x)) := by
  rw [solvatedChannel, Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos x), ne_of_gt (add_pos hb (Real.exp_pos x)),
    ne_of_gt (show 0 < Real.exp x + b by positivity)]
  ring

private theorem decay {r : ℝ} (hr : r < 0) :
    Tendsto (fun x : ℝ => Real.exp (r * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)

private theorem solvent_den_limit (b : ℝ) :
    Tendsto (fun x : ℝ => 1 + b * Real.exp (-x)) atTop (𝓝 1) := by
  simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul b).const_add 1

/-- Sublinear growth of the intrinsic rate is overcome by depletion of molecular acid. -/
theorem molecularChannel_tendsto_zero (k : ℝ → ℝ) {c a b : ℝ}
    (hk : ∀ x, k x = c * Real.exp (a * x)) (ha : a < 1) (hb : 0 < b) :
    Tendsto (molecularChannel k b) atTop (𝓝 0) := by
  change Tendsto (fun x => molecularChannel k b x) _ _
  simp only [fun x => molecular_scaled k hk b x hb]
  simpa [Pi.div_def] using (((decay (sub_neg.mpr ha)).const_mul (c * b)).div (solvent_den_limit b) one_ne_zero)

theorem solvatedChannel_tendsto_specific (p : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (solvatedChannel p b) atTop (𝓝 p) := by
  change Tendsto (fun x => solvatedChannel p b x) _ _
  simp only [fun x => solvated_scaled p b x hb]
  simpa [Pi.div_def] using (tendsto_const_nhds (x := p)).div (solvent_den_limit b) one_ne_zero

theorem leveledRate_tendsto_specific (k : ℝ → ℝ) {c a b : ℝ} (p : ℝ)
    (hk : ∀ x, k x = c * Real.exp (a * x)) (ha : a < 1) (hb : 0 < b) :
    Tendsto (leveledRate k p b) atTop (𝓝 p) := by
  change Tendsto (fun x => molecularChannel k b x + solvatedChannel p b x) _ _
  simpa [Pi.add_def] using
    (molecularChannel_tendsto_zero k hk ha hb).add (solvatedChannel_tendsto_specific p hb)

private theorem leveled_logSlope (k : ℝ → ℝ) {c a p b : ℝ}
    (hk : ∀ x, k x = c * Real.exp (a * x)) (hc : 0 ≤ c) (hp : 0 < p) (hb : 0 < b) (x : ℝ) :
    deriv (fun y => Real.log (leveledRate k p b y)) x =
      c * b * (Real.exp ((a - 1) * x) * (a - 1)) / (p + c * b * Real.exp ((a - 1) * x)) -
        b * (Real.exp (-x) * (-1)) / (1 + b * Real.exp (-x)) := by
  have hlog (y : ℝ) : Real.log (leveledRate k p b y) =
      Real.log (p + c * b * Real.exp ((a - 1) * y)) - Real.log (1 + b * Real.exp (-y)) := by
    rw [leveledRate, molecular_scaled k hk b y hb, solvated_scaled p b y hb, ← add_div,
      add_comm (c * b * _), Real.log_div (by positivity) (by positivity)]
  simp only [hlog]
  have hn := ((((hasDerivAt_id x).const_mul (a - 1)).exp.const_mul (c * b)).const_add p)
  have hd := (((hasDerivAt_id x).fun_neg.exp.const_mul b).const_add 1)
  simpa [Pi.sub_def] using
    ((hn.log (by dsimp; positivity)).sub (hd.log (by dsimp; positivity))).deriv

/-- The apparent log-rate slope tends to zero even at the upper endpoint. -/
theorem leveled_logSlope_tendsto_zero (k : ℝ → ℝ) {c a p b : ℝ}
    (hk : ∀ x, k x = c * Real.exp (a * x)) (hc : 0 ≤ c) (ha : a ≤ 1)
    (hp : 0 < p) (hb : 0 < b) :
    Tendsto (deriv (fun y => Real.log (leveledRate k p b y))) atTop (𝓝 0) := by
  change Tendsto (fun x => deriv _ x) _ _
  simp only [fun x => leveled_logSlope k hk hc hp hb x]
  have hd := (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (-1)).const_mul b).div
    (solvent_den_limit b) one_ne_zero
  have hden : Tendsto (fun x : ℝ => b * (Real.exp (-x) * (-1)) / (1 + b * Real.exp (-x)))
      atTop (𝓝 0) := by simpa [Pi.div_def, Function.comp_def] using hd
  rcases ha.lt_or_eq with hlt | rfl
  · have he := decay (sub_neg.mpr hlt)
    have hn := (((he.mul_const (a - 1)).const_mul (c * b)).div
      ((he.const_mul (c * b)).const_add p) (by simpa using hp.ne'))
    simpa [Pi.sub_def, Pi.div_def] using hn.sub hden
  · simpa using hden.neg

/-- At unit intrinsic slope the surviving molecular contribution is c times b. -/
theorem unitSlope_tendsto_residual (k : ℝ → ℝ) {c b : ℝ} (p : ℝ)
    (hk : ∀ x, k x = c * Real.exp (1 * x)) (hb : 0 < b) :
    Tendsto (leveledRate k p b) atTop (𝓝 (c * b + p)) := by
  have hm : Tendsto (molecularChannel k b) atTop (𝓝 (c * b)) := by
    change Tendsto (fun x => molecularChannel k b x) _ _
    simp only [fun x => molecular_scaled k hk b x hb, sub_self, zero_mul, Real.exp_zero, mul_one]
    simpa [Pi.div_def] using (tendsto_const_nhds (x := c * b)).div (solvent_den_limit b) one_ne_zero
  exact hm.add (solvatedChannel_tendsto_specific p hb)

/-- A flat limiting apparent slope does not identify specific catalysis on its own. -/
theorem unitSlope_not_specific (k : ℝ → ℝ) {c p b : ℝ}
    (hk : ∀ x, k x = c * Real.exp (1 * x)) (hc : 0 < c) (hp : 0 < p) (hb : 0 < b) :
    Tendsto (deriv (fun y => Real.log (leveledRate k p b y))) atTop (𝓝 0) ∧
      ¬ Tendsto (leveledRate k p b) atTop (𝓝 p) := by
  refine ⟨leveled_logSlope_tendsto_zero k hk hc.le le_rfl hp hb, fun h => ?_⟩
  have heq := tendsto_nhds_unique (unitSlope_tendsto_residual k p hk hb) h
  linarith [mul_pos hc hb]

/-- Positive thermodynamic scales and a subunit interpolation slope for solvent leveling. -/
structure ModelAssumptions where
  family : Family
  prefactor_pos : 0 < family.prefactor
  gasConstant_pos : 0 < family.gasConstant
  temperature_pos : 0 < family.temperature
  reactantWeight : ℝ
  productWeight : ℝ
  reactant_pos : 0 < reactantWeight
  product_nonneg : 0 ≤ productWeight
  protonCoefficient : ℝ
  proton_pos : 0 < protonCoefficient
  conjugateBase : ℝ
  base_pos : 0 < conjugateBase

private theorem model_inhabited : Nonempty ModelAssumptions :=
  ⟨{ family := ⟨1, 1, 1, 1⟩, prefactor_pos := by norm_num, gasConstant_pos := by norm_num,
     temperature_pos := by norm_num, reactantWeight := 1, productWeight := 1,
     reactant_pos := by norm_num, product_nonneg := by norm_num, protonCoefficient := 1,
     proton_pos := by norm_num, conjugateBase := 1, base_pos := by norm_num }⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let a := M.productWeight / (M.reactantWeight + M.productWeight)
    let k := M.family.intrinsic a
    a ∈ Set.Ico (0 : ℝ) 1 ∧ (∀ x, HasDerivAt (fun y => Real.log (k y)) a x) ∧
      Tendsto (leveledRate k M.protonCoefficient M.conjugateBase) atTop (𝓝 M.protonCoefficient) ∧
      Tendsto (deriv (fun y => Real.log (leveledRate k M.protonCoefficient M.conjugateBase y)))
        atTop (𝓝 0) := by
  dsimp only
  let a := M.productWeight / (M.reactantWeight + M.productWeight)
  have hs := add_pos_of_pos_of_nonneg M.reactant_pos M.product_nonneg
  have hlt : a < 1 := (div_lt_iff₀ hs).2 (by linarith [M.reactant_pos])
  have ht := (mul_pos M.gasConstant_pos M.temperature_pos).ne'
  have hk := intrinsic_eq_reference_mul_exp M.family M.prefactor_pos ht a
  have hc : 0 < M.family.rate a 0 := arrhenius_pos M.prefactor_pos
  exact ⟨⟨div_nonneg M.product_nonneg hs.le, hlt⟩,
    intrinsic_log_hasDerivAt M.family M.prefactor_pos ht a,
    leveledRate_tendsto_specific _ _ hk hlt M.base_pos,
    leveled_logSlope_tendsto_zero _ hk hc.le hlt.le M.proton_pos M.base_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  model_inhabited

end ChemPaperLib.Kinetics.AcidBaseCatalysis
