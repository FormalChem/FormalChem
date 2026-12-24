module

public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Electrochemistry.ElectrochemicalPotential
public import Chemlib.Electrochemistry.NernstEquation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Pourbaix predominance and carbonate buffering

## ModelAssumptions

- **Dimensions and positivity**: Activities are positive and dimensionless. With molar energies, R
  in J/(mol·K), T in K and F in C/mol, potentials are in volts. Physical R, T and F are positive.
- **Model choices**: The coordinates are electrode potential (Eh) and pH, in that order. At fixed
  oxidation and coordination states each species has affine free energy. Intercepts include fixed
  activity corrections. Equilibrium selects the global minimum over a finite nonempty species
  family and ignores kinetic metastability. A predominance domain may be empty or unbounded.
  Domains overlap exactly where species share the global minimum.
- **Water stability**: At unit gas and water activities each reduction half-reaction consumes one
  proton per electron. Both boundaries have slope `−s0` (about −0.0592 V per pH unit at 25 °C).
  For positive R, T and F, `nernstScale_pos` gives `0 < R T ln(10) / F`. Taking this ratio as
  `s0` satisfies the positivity hypothesis of `waterWindow_conv_of_pos` and
  `waterWindow_width_of_pos`. The underlying geometric results hold for any common slope.
  Fixed contributions enter the effective standard potentials. If `e0 < eO2`, `EH2_lt_EO2`
  proves that the oxygen boundary lies strictly above the hydrogen boundary at every pH.
- **Carbonate buffering**: For a closed dilute system with unit activity coefficients, take
  positive dissociation constants (physically K₁ > K₂), hydrogen concentration h and total
  inorganic carbon concentration C_T. In standard concentration units h = 10^(−pH).
  `alpha_crossovers_of_pos` restricts the algebraic crossover identities to positive K₁ and K₂,
  so both crossover concentrations and their denominators are positive.
  Carbonate alkalinity Alk_C = C_T(α₁ + 2α₂) excludes water and borate contributions.
  The Bjerrum fractions are dimensionless. Bicarbonate and carbonate contribute one and two
  equivalents per mole, respectively. Alkalinity therefore has
  units of equivalents per volume. The Revelle derivative follows the curve of fixed positive
  carbonate alkalinity L, with C = C_T and S = [CO₂*] = C α₀. The closed form defines
  `revelleFactor`, and `revelleFactor_eq_implicit` relates it to the derivatives along this curve.
- **Failure modes**: Variable activity coefficients change the concentration laws. Gas exchange
  breaks the closed carbon balance. Equal energies alone do not imply global predominance.
- **Prerequisite structure**: Ideal chemical potentials and reversible electrochemical balance give
  the affine energy and water lines. Two mass-action equations and carbon conservation determine
  the Bjerrum fractions.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix

noncomputable section

/-- Affine Gibbs energy as a function of electrode potential and pH. -/
def pourbaixG (a b c : ℝ) (x : ℝ × ℝ) : ℝ := a + b * x.1 + c * x.2

variable {ι : Type*}

/-- Points at which a species minimizes the Gibbs energy. -/
@[nolint unusedArguments]
def predominanceDomain [Fintype ι] [Nonempty ι] (g : ι → ℝ × ℝ → ℝ) (s : ι) : Set (ℝ × ℝ) :=
  {x | ∀ t, g s x ≤ g t x}

/-- Predominance region for a family of affine Gibbs energies. -/
def predominanceDomainAffine [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) (s : ι) : Set (ℝ × ℝ) :=
  predominanceDomain (fun t => pourbaixG (a t) (b t) (c t)) s

/-- Affine Pourbaix energy varies continuously. -/
theorem pourbaix_continuous (a b c : ℝ) : Continuous (pourbaixG a b c) := by
  unfold pourbaixG
  fun_prop

private theorem energy_combo (a b c u v : ℝ) (x y : ℝ × ℝ) (huv : u + v = 1) :
    pourbaixG a b c (u • x + v • y) = u * pourbaixG a b c x + v * pourbaixG a b c y := by
  change a + b * (u * x.1 + v * y.1) + c * (u * x.2 + v * y.2) = _
  unfold pourbaixG
  linear_combination -a * huv

/-- Affine predominance domains are closed. -/
theorem predominanceDomain_closed [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) (s : ι) :
    IsClosed (predominanceDomainAffine a b c s) := by
  let g := fun t => pourbaixG (a t) (b t) (c t)
  have h : predominanceDomainAffine a b c s = ⋂ t, {x | g s x ≤ g t x} := by
    ext x
    simp [predominanceDomainAffine, predominanceDomain, g]
  rw [h]
  exact isClosed_iInter fun t => isClosed_le (pourbaix_continuous ..) (pourbaix_continuous ..)

/-- Affine predominance domains are convex. -/
theorem predominanceDomain_convex [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) (s : ι) :
    Convex ℝ (predominanceDomainAffine a b c s) := by
  intro x hx y hy u v hu hv huv t
  change pourbaixG _ _ _ _ ≤ pourbaixG _ _ _ _
  rw [energy_combo _ _ _ _ _ _ _ huv, energy_combo _ _ _ _ _ _ _ huv]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx t) hu) (mul_le_mul_of_nonneg_left (hy t) hv)

/-- The predominance domains of a nonempty finite family cover the plane. -/
theorem predominanceDomain_cover [Fintype ι] [Nonempty ι] (g : ι → ℝ × ℝ → ℝ) :
    (⋃ s, predominanceDomain g s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_min_image (fun t => g t x) Finset.univ_nonempty
  exact Set.mem_iUnion.mpr ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- A species can have an empty predominance domain. -/
theorem predominanceDomain_can_be_empty :
    predominanceDomainAffine (fun s : Bool => if s then 1 else 0) (fun _ => 0)
      (fun _ => 0) true = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := hx false
  norm_num [pourbaixG] at h

/-- The species of energy zero wins against the species of energy Eh on the half-plane Eh ≥ 0. -/
theorem predominanceDomain_unbounded :
    ¬ Bornology.IsBounded (predominanceDomainAffine (fun _ : Bool => 0)
      (fun s => if s then 1 else 0) (fun _ => 0) false) := by
  intro h
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp h
  have axis (p : ℝ) : (0, p) ∈ predominanceDomainAffine (fun _ : Bool => 0)
      (fun s => if s then 1 else 0) (fun _ => 0) false := by
    intro s
    simp [pourbaixG]
  have bound := hM (axis (|M| + 1)) (axis 0)
  rw [Prod.dist_eq] at bound
  have hp := (le_max_right _ _).trans bound
  simp only [Real.dist_eq, sub_zero] at hp
  linarith [le_abs_self M, le_abs_self (|M| + 1)]

/-- Hydrogen evolution boundary as a function of pH. -/
def EH2 (e0 s0 pH : ℝ) : ℝ := e0 - s0 * pH
/-- Oxygen evolution boundary as a function of pH. -/
def EO2 (eO2 s0 pH : ℝ) : ℝ := eO2 - s0 * pH
/-- Potential difference between the two water stability boundaries. -/
def waterWidth (eO2 e0 : ℝ) : ℝ := eO2 - e0

/-- The magnitude of the Nernst slope is positive for positive physical parameters. -/
theorem nernstScale_pos {R T F : ℝ} (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    0 < R * T * Real.log 10 / F :=
  div_pos (mul_pos (mul_pos hR hT) (Real.log_pos (by norm_num))) hF

/-- A common pH correction preserves the strict order of the standard potentials. -/
theorem EH2_lt_EO2 {e0 eO2 : ℝ} (he : e0 < eO2) (s0 pH : ℝ) :
    EH2 e0 s0 pH < EO2 eO2 s0 pH :=
  sub_lt_sub_right he (s0 * pH)

/-- The open water stability window is convex. -/
theorem waterWindow_conv (e0 eO2 s0 : ℝ) :
    Convex ℝ {x : ℝ × ℝ | EH2 e0 s0 x.2 < x.1 ∧ x.1 < EO2 eO2 s0 x.2} := by
  let potential := LinearMap.fst ℝ ℝ ℝ + s0 • LinearMap.snd ℝ ℝ ℝ
  have h := (convex_Ioo (𝕜 := ℝ) e0 eO2).is_linear_preimage potential.isLinear
  convert h using 1
  ext x
  change (_ < _ ∧ _ < _) ↔ (e0 < x.1 + s0 * x.2 ∧ x.1 + s0 * x.2 < eO2)
  unfold EH2 EO2
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Parallel water boundaries have a positive width independent of pH. -/
theorem waterWindow_width {e0 eO2 : ℝ} (he : e0 < eO2) (s0 : ℝ) :
    (∀ pH, EO2 eO2 s0 pH - EH2 e0 s0 pH = waterWidth eO2 e0) ∧ 0 < waterWidth eO2 e0 := by
  exact ⟨fun _ => by unfold EO2 EH2 waterWidth; ring, sub_pos.mpr he⟩

/-- The water stability window is convex for a positive Nernst scale. -/
theorem waterWindow_conv_of_pos (e0 eO2 : ℝ) {s0 : ℝ} (_hs0 : 0 < s0) :
    Convex ℝ {x : ℝ × ℝ | EH2 e0 s0 x.2 < x.1 ∧ x.1 < EO2 eO2 s0 x.2} :=
  waterWindow_conv e0 eO2 s0

/-- With ordered standard potentials and a positive Nernst scale, the width is positive and
independent of pH. -/
theorem waterWindow_width_of_pos {e0 eO2 s0 : ℝ} (he : e0 < eO2) (_hs0 : 0 < s0) :
    (∀ pH, EO2 eO2 s0 pH - EH2 e0 s0 pH = waterWidth eO2 e0) ∧ 0 < waterWidth eO2 e0 :=
  waterWindow_width he s0

/-- The linear parts have coefficients b and c; a is the intercept. -/
theorem triplePoint_unique (a b c : ι → ℝ) (s t u : ι) {x y : ℝ × ℝ}
    (hd : (b s - b t) * (c s - c u) - (c s - c t) * (b s - b u) ≠ 0)
    (hxt : pourbaixG (a s) (b s) (c s) x = pourbaixG (a t) (b t) (c t) x)
    (hxu : pourbaixG (a s) (b s) (c s) x = pourbaixG (a u) (b u) (c u) x)
    (hyt : pourbaixG (a s) (b s) (c s) y = pourbaixG (a t) (b t) (c t) y)
    (hyu : pourbaixG (a s) (b s) (c s) y = pourbaixG (a u) (b u) (c u) y) : x = y := by
  unfold pourbaixG at hxt hxu hyt hyu
  apply Prod.ext <;> apply mul_left_cancel₀ hd
  · linear_combination (c s - c u) * (hxt - hyt) - (c s - c t) * (hxu - hyu)
  · linear_combination (b s - b t) * (hxu - hyu) - (b s - b u) * (hxt - hyt)

/-- Stable triple coexistence requires global minimality of the common energy. -/
theorem triplePoint_stable_requires_global_lowest [Fintype ι] [Nonempty ι]
    (a b c : ι → ℝ) (s t u : ι) (x : ℝ × ℝ) :
    (x ∈ predominanceDomainAffine a b c s ∧ x ∈ predominanceDomainAffine a b c t ∧
      x ∈ predominanceDomainAffine a b c u) ↔
      pourbaixG (a s) (b s) (c s) x = pourbaixG (a t) (b t) (c t) x ∧
      pourbaixG (a s) (b s) (c s) x = pourbaixG (a u) (b u) (c u) x ∧
      ∀ k, pourbaixG (a s) (b s) (c s) x ≤ pourbaixG (a k) (b k) (c k) x := by
  constructor
  · rintro ⟨hs, ht, hu⟩
    exact ⟨le_antisymm (hs t) (ht s), le_antisymm (hs u) (hu s), hs⟩
  · rintro ⟨hst, hsu, hs⟩
    exact ⟨hs, fun k => hst.ge.trans (hs k), fun k => hsu.ge.trans (hs k)⟩

/-- Common denominator of the carbonate distribution fractions. -/
def carbDenom (K1 K2 h : ℝ) : ℝ := h ^ 2 + K1 * h + K1 * K2
/-- Fraction of dissolved inorganic carbon as dissolved carbon dioxide. -/
def alpha0 (K1 K2 h : ℝ) : ℝ := h ^ 2 / carbDenom K1 K2 h
/-- Bicarbonate fraction of dissolved inorganic carbon. -/
def alpha1 (K1 K2 h : ℝ) : ℝ := K1 * h / carbDenom K1 K2 h
/-- Carbonate fraction of dissolved inorganic carbon. -/
def alpha2 (K1 K2 h : ℝ) : ℝ := K1 * K2 / carbDenom K1 K2 h

/-- Alkalinity contributed by bicarbonate and carbonate. -/
def carbAlk (K1 K2 h CT : ℝ) : ℝ := CT * (alpha1 K1 K2 h + 2 * alpha2 K1 K2 h)
/-- Total inorganic carbon at fixed carbonate alkalinity. -/
def fixedAlkCT (K1 K2 L h : ℝ) : ℝ := L / (alpha1 K1 K2 h + 2 * alpha2 K1 K2 h)
/-- Dissolved carbon dioxide at fixed carbonate alkalinity. -/
def fixedAlkCO2 (K1 K2 L h : ℝ) : ℝ := fixedAlkCT K1 K2 L h * alpha0 K1 K2 h

/-- Relative carbon dioxide response to total carbon at fixed alkalinity. -/
def revelleFactor (K1 K2 h : ℝ) : ℝ :=
  1 + K1 * (h + 2 * K2) ^ 2 / (h * (h ^ 2 + 4 * K2 * h + K1 * K2))

variable {K1 K2 h L : ℝ}

private theorem denom_pos (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) : 0 < carbDenom K1 K2 h := by
  unfold carbDenom
  positivity

/-- All three carbonate fractions are positive. -/
theorem alpha_pos (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    0 < alpha0 K1 K2 h ∧ 0 < alpha1 K1 K2 h ∧ 0 < alpha2 K1 K2 h := by
  have hd := denom_pos hk hj hh
  exact ⟨div_pos (sq_pos_of_pos hh) hd, div_pos (mul_pos hk hh) hd, div_pos (mul_pos hk hj) hd⟩

/-- The carbonate fractions sum to one. -/
theorem alpha_sum_one (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    alpha0 K1 K2 h + alpha1 K1 K2 h + alpha2 K1 K2 h = 1 := by
  rw [alpha0, alpha1, alpha2, ← add_div, ← add_div]
  exact div_self (denom_pos hk hj hh).ne'

private theorem hydrogen_order {p q : ℝ} (hpq : p < q) :
    (10 : ℝ) ^ (-q) < 10 ^ (-p) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hpq)

/-- The dissolved carbon dioxide fraction decreases with pH. -/
theorem alpha0_strictAnti_pH (hk : 0 < K1) (hj : 0 < K2) :
    StrictAnti (fun p : ℝ => alpha0 K1 K2 (10 ^ (-p))) := by
  intro p q hpq
  let x : ℝ := 10 ^ (-q)
  let y : ℝ := 10 ^ (-p)
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hxy : x < y := hydrogen_order hpq
  have hy := hx.trans hxy
  change x ^ 2 / carbDenom K1 K2 x < y ^ 2 / carbDenom K1 K2 y
  apply (div_lt_div_iff₀ (denom_pos hk hj hx) (denom_pos hk hj hy)).mpr
  have hdiff : 0 < K1 * (y - x) * (x * y + K2 * (x + y)) := by
    exact mul_pos (mul_pos hk (sub_pos.mpr hxy)) (by positivity)
  unfold carbDenom
  linarith only [hdiff]

/-- The carbonate fraction increases with pH. -/
theorem alpha2_strictMono_pH (hk : 0 < K1) (hj : 0 < K2) :
    StrictMono (fun p : ℝ => alpha2 K1 K2 (10 ^ (-p))) := by
  intro p q hpq
  have hx : 0 < (10 : ℝ) ^ (-q) := Real.rpow_pos_of_pos (by norm_num) _
  have hxy := hydrogen_order hpq
  apply div_lt_div_of_pos_left (mul_pos hk hj) (denom_pos hk hj hx)
  unfold carbDenom
  gcongr

/-- A sharp upper bound on bicarbonate fraction, with its complete equality condition. -/
theorem alpha1_max_iff (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    alpha1 K1 K2 h ≤ K1 / (2 * Real.sqrt (K1 * K2) + K1) ∧
    (alpha1 K1 K2 h = K1 / (2 * Real.sqrt (K1 * K2) + K1) ↔ h = Real.sqrt (K1 * K2)) := by
  let r := Real.sqrt (K1 * K2)
  have _hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hk hj)
  have hr2 : r ^ 2 = K1 * K2 := Real.sq_sqrt (mul_pos hk hj).le
  have hden : 0 < 2 * r + K1 := by positivity
  have gap : K1 * carbDenom K1 K2 h - K1 * h * (2 * r + K1) = K1 * (h - r) ^ 2 := by
    unfold carbDenom
    linear_combination -K1 * hr2
  unfold alpha1
  constructor
  · apply (div_le_div_iff₀ (denom_pos hk hj hh) hden).mpr
    linarith only [gap, mul_nonneg hk.le (sq_nonneg (h - r))]
  · rw [div_eq_div_iff (denom_pos hk hj hh).ne' hden.ne']
    constructor
    · intro heq
      have hz : K1 * (h - r) ^ 2 = 0 := by linarith only [gap, heq]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hk.ne'))
    · intro heq
      change h = r at heq
      rw [heq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at gap
      rw [heq]
      linarith only [gap]

/-- Adjacent carbonate fractions coincide at their dissociation thresholds. -/
theorem alpha_crossovers (K1 K2 : ℝ) :
    alpha0 K1 K2 K1 = alpha1 K1 K2 K1 ∧ alpha1 K1 K2 K2 = alpha2 K1 K2 K2 := by
  simp [alpha0, alpha1, alpha2, pow_two]

/-- Adjacent Bjerrum fractions coincide at the respective positive dissociation constants. -/
theorem alpha_crossovers_of_pos (_hk : 0 < K1) (_hj : 0 < K2) :
    alpha0 K1 K2 K1 = alpha1 K1 K2 K1 ∧ alpha1 K1 K2 K2 = alpha2 K1 K2 K2 :=
  alpha_crossovers K1 K2

/-- The fixed-alkalinity carbon concentration is positive and recovers the target. -/
theorem carbAlk_fixedAlkCT (hk : 0 < K1) (hj : 0 < K2) (hl : 0 < L) (hh : 0 < h) :
    carbAlk K1 K2 h (fixedAlkCT K1 K2 L h) = L ∧ 0 < fixedAlkCT K1 K2 L h := by
  obtain ⟨_, h₁, h₂⟩ := alpha_pos hk hj hh
  have ha : 0 < alpha1 K1 K2 h + 2 * alpha2 K1 K2 h := by positivity
  exact ⟨div_mul_cancel₀ L ha.ne', div_pos hl ha⟩

private theorem ct_ratio (K1 K2 L h : ℝ) :
    fixedAlkCT K1 K2 L h = L * carbDenom K1 K2 h / (K1 * (h + 2 * K2)) := by
  rw [fixedAlkCT, alpha1, alpha2, mul_div_assoc', ← add_div, div_div_eq_mul_div]
  congr 1
  ring

private theorem co2_ratio (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    fixedAlkCO2 K1 K2 L h = L * h ^ 2 / (K1 * (h + 2 * K2)) := by
  rw [fixedAlkCO2, ct_ratio, alpha0]
  field_simp [(denom_pos hk hj hh).ne']

private theorem alkDen_hasDerivAt (K1 K2 h : ℝ) :
    HasDerivAt (fun z => K1 * (z + 2 * K2)) K1 h := by
  simpa using (((hasDerivAt_id h).add_const (2 * K2)).const_mul K1)

/-- Total carbon has positive derivative in proton concentration at fixed alkalinity. -/
theorem fixedAlkCT_hasDerivAt (hk : 0 < K1) (hj : 0 < K2) (hl : 0 < L) (hh : 0 < h) :
    HasDerivAt (fixedAlkCT K1 K2 L)
      (L * (h ^ 2 + 4 * K2 * h + K1 * K2) / (K1 * (h + 2 * K2) ^ 2)) h ∧
      0 < deriv (fixedAlkCT K1 K2 L) h := by
  have hs : 0 < h + 2 * K2 := by positivity
  have hD : HasDerivAt (carbDenom K1 K2) (2 * h + K1) h := by
    convert (((hasDerivAt_pow 2 h).add ((hasDerivAt_id h).const_mul K1)).add_const
      (K1 * K2)) using 1
    · rfl
    · norm_num
  have hC := (hD.const_mul L).fun_div (alkDen_hasDerivAt K1 K2 h) (mul_pos hk hs).ne'
  have hcoeff : (L * (2 * h + K1) * (K1 * (h + 2 * K2)) - L * carbDenom K1 K2 h * K1) /
      (K1 * (h + 2 * K2)) ^ 2 = L * (h ^ 2 + 4 * K2 * h + K1 * K2) / (K1 * (h + 2 * K2) ^ 2) := by
    unfold carbDenom
    field_simp
    ring
  rw [show fixedAlkCT K1 K2 L = _ from funext (ct_ratio K1 K2 L)]
  rw [← hcoeff]
  exact ⟨hC, by rw [hC.deriv, hcoeff]; positivity⟩

private theorem co2_hasDerivAt (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    HasDerivAt (fixedAlkCO2 K1 K2 L)
      (L * h * (h + 4 * K2) / (K1 * (h + 2 * K2) ^ 2)) h := by
  have hs : 0 < h + 2 * K2 := by positivity
  have hS := ((hasDerivAt_pow 2 h).const_mul L).fun_div
    (alkDen_hasDerivAt K1 K2 h) (mul_pos hk hs).ne'
  apply HasDerivAt.congr_of_eventuallyEq (f := fun z => L * z ^ 2 / (K1 * (z + 2 * K2)))
  · convert hS using 1
    norm_num
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hh] with z hz using co2_ratio hk hj hz

/-- Explicit rational expression for the Revelle factor. -/
theorem revelleFactor_eq_closed (K1 K2 h : ℝ) :
    revelleFactor K1 K2 h =
      1 + K1 * (h + 2 * K2) ^ 2 / (h * (h ^ 2 + 4 * K2 * h + K1 * K2)) := rfl

/-- The Revelle factor equals the ratio of relative concentration derivatives. -/
theorem revelleFactor_eq_implicit (hk : 0 < K1) (hj : 0 < K2) (hl : 0 < L) (hh : 0 < h) :
    (fixedAlkCT K1 K2 L h / fixedAlkCO2 K1 K2 L h) *
      (deriv (fixedAlkCO2 K1 K2 L) h / deriv (fixedAlkCT K1 K2 L) h) = revelleFactor K1 K2 h := by
  rw [ct_ratio, co2_ratio hk hj hh, (co2_hasDerivAt hk hj hh).deriv,
    (fixedAlkCT_hasDerivAt hk hj hl hh).1.deriv, revelleFactor_eq_closed]
  have _hs : 0 < h + 2 * K2 := by positivity
  have _hd : 0 < h ^ 2 + 4 * K2 * h + K1 * K2 := by positivity
  unfold carbDenom
  field_simp
  ring

/-- The Revelle factor exceeds one. -/
theorem revelle_gt_one (hk : 0 < K1) (hj : 0 < K2) (hh : 0 < h) :
    1 < revelleFactor K1 K2 h := by
  rw [revelleFactor_eq_closed, lt_add_iff_pos_right]
  positivity

open Chemlib.Thermodynamics Chemlib.Electrochemistry

/-- The proton chemical potential is affine in pH. -/
theorem proton_chemicalPotential_pH (muH0 R T pH : ℝ) :
    ChemicalPotential.chemicalPotential muH0 R T ((10 : ℝ) ^ (-pH)) =
      muH0 - R * T * Real.log 10 * pH := by
  rw [ChemicalPotential.chemicalPotential, Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
  ring

/-- Electrochemical reaction energy yields the affine Pourbaix expression. -/
theorem pourbaixG_of_electrochem_reaction
    {muProd0 muReact0 muH0 R T aProd aReact n m F muE phiAlpha phiBeta pH : ℝ}
    (hProd : 0 < aProd) (hReact : 0 < aReact) :
    (ChemicalPotential.chemicalPotential muProd0 R T aProd -
      ChemicalPotential.chemicalPotential muReact0 R T aReact -
      m * ChemicalPotential.chemicalPotential muH0 R T ((10 : ℝ) ^ (-pH))) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) F phiBeta) =
    pourbaixG ((muProd0 - muReact0 - m * muH0) + R * T * Real.log (aProd / aReact))
      (n * F) (m * (R * T * Real.log 10)) (phiBeta - phiAlpha, pH) := by
  rw [proton_chemicalPotential_pH, Real.log_div hProd.ne' hReact.ne']
  unfold ChemicalPotential.chemicalPotential ElectrochemicalPotential.electrochem pourbaixG
  dsimp
  ring

/-- Hydrogen balance gives the lower water stability boundary. -/
theorem waterBoundary_of_electrochem_balance
    {R T F muH0 muE phiAlpha phiBeta pH : ℝ} {n : ℕ+}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hbal : NernstEquation.reactionGibbs (fun _ : Unit => -((n : ℕ) : ℤ))
        (fun _ => ChemicalPotential.chemicalPotential muH0 R T ((10 : ℝ) ^ (-pH))) +
      ((n : ℕ) : ℝ) * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha = EH2
      (NernstEquation.cellPotentialOfGibbs
        (NernstEquation.standardReactionGibbs (fun _ : Unit => -((n : ℕ) : ℤ)) (fun _ => muH0))
        (n : ℕ) F)
      (R * T * Real.log 10 / F) pH := by
  have ha : ∀ _ : Unit, 0 < (10 : ℝ) ^ (-pH) :=
    fun _ => Real.rpow_pos_of_pos (by norm_num) _
  rw [NernstEquation.nernst_of_ideal_electrochem_balance hR hT (by exact_mod_cast n.pos)
    hF ha hbal, NernstEquation.nernst, EH2,
    ChemicalPotential.log_reactionQuotientInt _ _ ha]
  simp only [Fintype.sum_unique, Int.cast_neg, Int.cast_natCast,
    Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
  congr 1
  field_simp

/-- Oxygen balance gives the upper water stability boundary. -/
theorem waterBoundary_EO2_of_electrochem_balance
    {R T F muH0 muE phiAlpha phiBeta pH : ℝ} {n : ℕ+}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hbal : NernstEquation.reactionGibbs (fun _ : Unit => -((n : ℕ) : ℤ))
        (fun _ => ChemicalPotential.chemicalPotential muH0 R T ((10 : ℝ) ^ (-pH))) +
      ((n : ℕ) : ℝ) * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha = EO2
      (NernstEquation.cellPotentialOfGibbs
        (NernstEquation.standardReactionGibbs (fun _ : Unit => -((n : ℕ) : ℤ)) (fun _ => muH0))
        (n : ℕ) F)
      (R * T * Real.log 10 / F) pH := by
  exact waterBoundary_of_electrochem_balance (n := n) (muH0 := muH0)
    (R := R) (T := T) (pH := pH) (muE := muE) hR hT hF hbal

/-- Equal Gibbs energies determine the affine phase boundary. -/
theorem predominance_boundary_of_equal_gibbs
    {a₁ a₂ b₁ b₂ c₁ c₂ E pH : ℝ} (hb : b₁ ≠ b₂)
    (heq : pourbaixG a₁ b₁ c₁ (E, pH) = pourbaixG a₂ b₂ c₂ (E, pH)) :
    E = (a₂ - a₁) / (b₁ - b₂) - ((c₁ - c₂) / (b₁ - b₂)) * pH := by
  have hd := sub_ne_zero.mpr hb
  simp only [pourbaixG] at heq
  field_simp
  linear_combination heq

/-- The dissociation equilibria yield the Bjerrum species fractions. -/
theorem bjerrum_of_dissociation_equilibria
    {K1 K2 h co2 bicarb carb CT : ℝ} (hk1 : 0 < K1) (hk2 : 0 < K2) (hh : 0 < h)
    (h1 : h * bicarb = K1 * co2) (h2 : h * carb = K2 * bicarb)
    (hbal : co2 + bicarb + carb = CT) :
    co2 = CT * alpha0 K1 K2 h ∧ bicarb = CT * alpha1 K1 K2 h ∧ carb = CT * alpha2 K1 K2 h := by
  have hd := (denom_pos hk1 hk2 hh).ne'
  have hc : co2 = CT * alpha0 K1 K2 h := by
    rw [alpha0, ← mul_div_assoc, eq_div_iff hd]
    unfold carbDenom
    linear_combination h ^ 2 * hbal - (h + K2) * h1 - h * h2
  have hb : bicarb = CT * alpha1 K1 K2 h := by
    apply mul_left_cancel₀ hh.ne'
    rw [h1, hc, alpha0, alpha1]
    ring
  refine ⟨hc, hb, mul_left_cancel₀ hh.ne' ?_⟩
  rw [h2, hb, alpha1, alpha2]
  ring

/-- Chemical potential balance gives the carbon dioxide dissociation law. -/
theorem dissociation_of_chemicalPotential_eq
    {muCO2 muH muBicarb R T h co2 bicarb : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hh : 0 < h) (hco2 : 0 < co2) (hb : 0 < bicarb)
    (heq : ChemicalPotential.chemicalPotential muCO2 R T co2 =
      ChemicalPotential.chemicalPotential muH R T h +
        ChemicalPotential.chemicalPotential muBicarb R T bicarb) :
    h * bicarb = Real.exp ((muCO2 - muH - muBicarb) / (R * T)) * co2 := by
  unfold ChemicalPotential.chemicalPotential at heq
  have he : (muCO2 - muH - muBicarb) / (R * T) = Real.log (h * bicarb / co2) := by
    rw [Real.log_div (mul_pos hh hb).ne' hco2.ne', Real.log_mul hh.ne' hb.ne',
      div_eq_iff (mul_pos hR hT).ne']
    linear_combination heq
  rw [he, Real.exp_log (div_pos (mul_pos hh hb) hco2), div_mul_cancel₀ _ hco2.ne']

end
end FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix
