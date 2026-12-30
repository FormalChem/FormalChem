module

public import FormalChem.Biochemistry.QSSA
public import Chemlib.Kinetics.FirstOrderRateLaws

/-!
# Competitive and noncompetitive enzyme inhibition

Segel, *Enzyme Kinetics* (1975), chapters 3–4. Only ES turns over. Substrate
and inhibitor denote free concentrations. The dimensionless inhibitor loads
on E and ES are respectively `I / Ki` and `I / Ki'` for a binding site, and
zero for an absent site. The substrate balance uses the QSSA Michaelis constant.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Kinetics.EnzymeInhibition

open Filter Topology
open FormalChem.Biochemistry.QSSA (MMParams)

noncomputable section

/-- The four enzyme species E, ES, EI, ESI. -/
structure Species where
  /-- Free enzyme concentration. -/
  e : ℝ
  /-- Enzyme–substrate complex concentration. -/
  es : ℝ
  /-- Enzyme–inhibitor complex concentration. -/
  ei : ℝ
  /-- Ternary complex concentration. -/
  esi : ℝ

/-- Enzyme conservation, the substrate nullcline, and the two rapid binding equilibria.
The loads `r` and `r'` are ratios of bound to unbound concentrations. -/
structure AtEquilibrium (P : MMParams) (S r r' : ℝ) (c : Species) : Prop where
  conservation : c.e + c.es + c.ei + c.esi = P.e0
  substrate : c.e * S = P.K_M * c.es
  freeBinding : c.ei = c.e * r
  complexBinding : c.esi = c.es * r'

variable (P : MMParams)

/-- Maximum enzyme turnover rate. -/
def vmax : ℝ := P.k2 * P.e0

/-- Reaction velocity under the specified inhibition factors. -/
def velocity (c : Species) : ℝ := P.k2 * c.es

private theorem first_order_trajectory {k : ℝ} {x : ℝ → ℝ}
    (hx : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k x) (t : ℝ) :
    x t = x 0 * Real.exp (-k * t) := by
  have h (s : ℝ) : HasDerivAt (fun u => x u * Real.exp (k * u)) 0 s := by
    apply ((hx s).fun_mul (((hasDerivAt_id s).const_mul k).exp)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t 0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using he

/-- The catalytic channel alone consumes ES by a first-order step. Its initial
loss flux is the equilibrium turnover velocity when initialized at that ES level. -/
theorem single_turnover_flux (c : Species) {x : ℝ → ℝ}
    (hx : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution P.k2 x) (h₀ : x 0 = c.es) (t : ℝ) :
    -deriv x t = velocity P c * Real.exp (-P.k2 * t) := by
  rw [(hx t).deriv, first_order_trajectory hx t, h₀, velocity]
  ring

/-- In concentration units these are precisely the four mixed-network equations. -/
theorem mixed_mass_action_iff {S I Ki Ki' : ℝ} (hK : 0 < Ki) (hK' : 0 < Ki')
    (c : Species) :
    AtEquilibrium P S (I / Ki) (I / Ki') c ↔
      c.e + c.es + c.ei + c.esi = P.e0 ∧ c.e * S = P.K_M * c.es ∧
      c.ei * Ki = c.e * I ∧ c.esi * Ki' = c.es * I := by
  simp only [← eq_div_iff hK.ne', ← eq_div_iff hK'.ne', mul_div_assoc]
  exact ⟨fun h => ⟨h.conservation, h.substrate, h.freeBinding, h.complexBinding⟩,
    fun ⟨ht, hs, hi, hi'⟩ => ⟨ht, hs, hi, hi'⟩⟩

private theorem denominator_pos {S r r' : ℝ} (hs : 0 ≤ S) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    0 < P.K_M * (1 + r) + S * (1 + r') := by
  have := P.K_M_pos
  positivity

/-- Eliminate EI and ESI from conservation, then eliminate free E with the
substrate balance. The resulting ES concentration holds for every equilibrium. -/
theorem active_complex_eq {S r r' : ℝ} {c : Species} (h : AtEquilibrium P S r r' c)
    (hs : 0 ≤ S) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    c.es = P.e0 * S / (P.K_M * (1 + r) + S * (1 + r')) := by
  apply (eq_div_iff (denominator_pos P hs hr hr').ne').2
  rw [← h.conservation, h.freeBinding, h.complexBinding]
  linear_combination -(1 + r) * h.substrate

/-- Construct a state by normalizing the relative occupancies of E, ES, EI and ESI. -/
def populations (S r r' : ℝ) : Species :=
  let q := S / P.K_M
  let e := P.e0 / ((1 + r) + q * (1 + r'))
  ⟨e, e * q, e * r, e * q * r'⟩

/-- The explicit enzyme populations satisfy the equilibrium balances. -/
theorem populations_equilibrium {S r r' : ℝ} (hs : 0 ≤ S) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    AtEquilibrium P S r r' (populations P S r r') := by
  let q := S / P.K_M
  have hq : 0 ≤ q := div_nonneg hs P.K_M_pos.le
  have hd : 0 < (1 + r) + q * (1 + r') := by positivity
  let e := P.e0 / ((1 + r) + q * (1 + r'))
  refine ⟨?_, ?_, rfl, rfl⟩
  · change e + e * q + e * r + e * q * r' = P.e0
    calc
      _ = e * ((1 + r) + q * (1 + r')) := by ring
      _ = _ := div_mul_cancel₀ _ hd.ne'
  · change e * S = P.K_M * (e * (S / P.K_M))
    field_simp [P.K_M_pos.ne']

/-- Assay velocity is catalytic turnover of the active population. -/
def rate (S r r' : ℝ) : ℝ := velocity P (populations P S r r')

/-- The equilibrium turnover agrees with the inhibited rate formula. -/
theorem rate_eq {S r r' : ℝ} (hs : 0 ≤ S) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    rate P S r r' = vmax P * S / (P.K_M * (1 + r) + S * (1 + r')) := by
  rw [rate, velocity, active_complex_eq P (populations_equilibrium P hs hr hr') hs hr hr', vmax]
  ring

/-- The two factors in the mixed denominator are α and α′. -/
theorem mixed_rate {S I Ki Ki' : ℝ} (hs : 0 ≤ S) (hi : 0 ≤ I)
    (hK : 0 < Ki) (hK' : 0 < Ki') :
    rate P S (I / Ki) (I / Ki') =
      vmax P * S / (P.K_M * (1 + I / Ki) + S * (1 + I / Ki')) :=
  rate_eq P hs (div_nonneg hi hK.le) (div_nonneg hi hK'.le)

/-- Competitive inhibition conserves the total enzyme concentration. -/
theorem competitive_conservation {S r : ℝ} {c : Species} (h : AtEquilibrium P S r 0 c) :
    c.esi = 0 ∧ c.e + c.es + c.ei = P.e0 := by
  have hz : c.esi = 0 := by simpa using h.complexBinding
  exact ⟨hz, by simpa [hz] using h.conservation⟩

/-- Competitive binding increases the apparent Km and retains the catalytic capacity. -/
theorem competitive_rate {S I Ki : ℝ} (hs : 0 ≤ S) (hi : 0 ≤ I) (hK : 0 < Ki) :
    rate P S (I / Ki) 0 = vmax P * S / (P.K_M * (1 + I / Ki) + S) := by
  simpa using rate_eq P hs (div_nonneg hi hK.le) le_rfl

/-- Equal affinities for E and ES reduce capacity while retaining Km. -/
theorem noncompetitive_rate {S I Ki : ℝ} (hs : 0 ≤ S) (hi : 0 ≤ I) (hK : 0 < Ki) :
    rate P S (I / Ki) (I / Ki) = (vmax P / (1 + I / Ki)) * S / (P.K_M + S) := by
  rw [mixed_rate P hs hi hK hK, ← add_mul, div_mul_eq_div_div]
  ring

/-- Binding only ES reduces both apparent parameters by the same factor. -/
theorem uncompetitive_rate {S I Ki' : ℝ} (hs : 0 ≤ S) (hi : 0 ≤ I) (hK' : 0 < Ki') :
    rate P S 0 (I / Ki') =
      (vmax P / (1 + I / Ki')) * S / (P.K_M / (1 + I / Ki') + S) := by
  have hr := div_nonneg hi hK'.le
  have ha : 0 < 1 + I / Ki' := by positivity
  rw [rate_eq P hs le_rfl hr]
  simp only [add_zero, mul_one]
  rw [div_add' _ _ _ ha.ne']
  field_simp

/-- At equal inhibitor affinity the substrate concentration giving half the
apparent maximal velocity is precisely the uninhibited Michaelis constant. -/
theorem noncompetitive_half_saturation_iff {S I Ki : ℝ} (hs : 0 ≤ S) (hi : 0 ≤ I) (hK : 0 < Ki) :
    rate P S (I / Ki) (I / Ki) = (vmax P / (1 + I / Ki)) / 2 ↔ S = P.K_M := by
  have _hr := div_nonneg hi hK.le
  have hv := div_pos (show 0 < vmax P from mul_pos P.hk2 P.he0)
    (show 0 < 1 + I / Ki by positivity)
  rw [noncompetitive_rate P hs hi hK, div_eq_div_iff (add_pos_of_pos_of_nonneg P.K_M_pos hs).ne'
    (by norm_num), mul_assoc, mul_right_inj' hv.ne']
  constructor <;> intro h <;> linarith

private theorem saturation_limit (V K : ℝ) (hK : 0 < K) :
    Tendsto (fun S : ℝ => V * S / (K + S)) atTop (𝓝 V) := by
  have hz : Tendsto (fun S : ℝ => (V * K) / (K + S)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop K tendsto_id)
  apply (show Tendsto (fun S : ℝ => V - V * K / (K + S)) atTop (𝓝 V) by
    simpa using hz.const_sub V).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hs
  field_simp [(add_pos_of_pos_of_nonneg hK hs).ne']
  ring

/-- Saturation limit under competitive inhibition. -/
theorem competitive_saturation {I Ki : ℝ} (hi : 0 ≤ I) (hK : 0 < Ki) :
    Tendsto (fun S => rate P S (I / Ki) 0) atTop (𝓝 (vmax P)) := by
  have _hr := div_nonneg hi hK.le
  apply (saturation_limit (vmax P) _ (mul_pos P.K_M_pos (show 0 < 1 + I / Ki by positivity))).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hs
  exact (competitive_rate P hs hi hK).symm

/-- Saturation limit under noncompetitive inhibition. -/
theorem noncompetitive_saturation {I Ki : ℝ} (hi : 0 ≤ I) (hK : 0 < Ki) :
    Tendsto (fun S => rate P S (I / Ki) (I / Ki)) atTop (𝓝 (vmax P / (1 + I / Ki))) := by
  apply (saturation_limit _ _ P.K_M_pos).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hs
  exact (noncompetitive_rate P hs hi hK).symm

private theorem vmax_pos : 0 < vmax P := mul_pos P.hk2 P.he0

/-- The competitive rate decreases with inhibitor concentration. -/
theorem competitive_strictAntiOn {S Ki : ℝ} (hs : 0 < S) (hK : 0 < Ki) :
    StrictAntiOn (fun I => rate P S (I / Ki) 0) (Set.Ici 0) := by
  intro I hi J hj hij
  dsimp only
  rw [competitive_rate P hs.le hj hK, competitive_rate P hs.le hi hK]
  have hr := div_nonneg hi hK.le
  have hd : 0 < P.K_M * (1 + I / Ki) + S :=
    add_pos (mul_pos P.K_M_pos (by positivity)) hs
  exact div_lt_div_of_pos_left (mul_pos (vmax_pos P) hs) hd
    (by gcongr; exact P.K_M_pos)

/-- The reciprocal line as a function of x = 1/S, including its extrapolated intercepts. -/
def reciprocalLine (slope intercept x : ℝ) : ℝ := slope * x + intercept

/-- Reciprocal rate law for competitive inhibition. -/
theorem competitive_lineweaver_burk {S I Ki : ℝ} (hs : 0 < S) (hi : 0 ≤ I) (hK : 0 < Ki) :
    1 / rate P S (I / Ki) 0 =
      reciprocalLine ((1 + I / Ki) * (P.K_M / vmax P)) (1 / vmax P) (1 / S) := by
  rw [competitive_rate P hs.le hi hK, reciprocalLine]
  field_simp [(vmax_pos P).ne', hs.ne']

/-- Positive competitive inhibitor strictly increases the reciprocal slope.
All competitive reciprocal lines meet at the uninhibited y-intercept. -/
theorem competitive_slope_and_intercept {I Ki : ℝ} (hi : 0 < I) (hK : 0 < Ki) :
    P.K_M / vmax P < (1 + I / Ki) * (P.K_M / vmax P) ∧
    reciprocalLine ((1 + I / Ki) * (P.K_M / vmax P)) (1 / vmax P) 0 = 1 / vmax P := by
  refine ⟨?_, by simp [reciprocalLine]⟩
  rw [add_mul, one_mul]
  exact lt_add_of_pos_right _ (mul_pos (div_pos hi hK) (div_pos P.K_M_pos (vmax_pos P)))

/-- Reciprocal rate law for noncompetitive inhibition. -/
theorem noncompetitive_lineweaver_burk {S I Ki : ℝ} (hs : 0 < S) (hi : 0 ≤ I) (hK : 0 < Ki) :
    1 / rate P S (I / Ki) (I / Ki) =
      reciprocalLine ((1 + I / Ki) * (P.K_M / vmax P)) ((1 + I / Ki) * (1 / vmax P)) (1 / S) := by
  rw [mixed_rate P hs.le hi hK hK, reciprocalLine]
  field_simp [(vmax_pos P).ne', hs.ne']

/-- Horizontal intercept of the noncompetitive reciprocal plot. -/
theorem noncompetitive_x_intercept {I Ki : ℝ} (hi : 0 ≤ I) (hK : 0 < Ki) (x : ℝ) :
    reciprocalLine ((1 + I / Ki) * (P.K_M / vmax P)) ((1 + I / Ki) * (1 / vmax P)) x = 0 ↔
      x = -1 / P.K_M := by
  have _hr := div_nonneg hi hK.le
  have ha : 0 < 1 + I / Ki := by positivity
  have he : reciprocalLine ((1 + I / Ki) * (P.K_M / vmax P)) ((1 + I / Ki) * (1 / vmax P)) x =
      ((1 + I / Ki) / vmax P) * (P.K_M * x + 1) := by unfold reciprocalLine; ring
  rw [he, mul_eq_zero, or_iff_right (div_ne_zero ha.ne' (vmax_pos P).ne'), eq_div_iff P.K_M_pos.ne']
  constructor <;> intro h <;> linarith [mul_comm P.K_M x]

/-- Half inhibition at fixed substrate is measured against the inhibitor-free assay. -/
def IsHalfInhibitory (v : ℝ → ℝ) (I : ℝ) : Prop := 0 < I ∧ v I = v 0 / 2

/-- Select the half-inhibitory concentration from the measured response. Its
existence and uniqueness are established below for each mechanism at positive S. -/
def ic50 (v : ℝ → ℝ) : ℝ := Classical.epsilon (IsHalfInhibitory v)

/-- For an assay with a unique half-response, the selected concentration has that response. -/
theorem ic50_spec {v : ℝ → ℝ} (h : ∃! I, IsHalfInhibitory v I) :
    ∀ I, IsHalfInhibitory v I ↔ I = ic50 v := by
  have hsel : IsHalfInhibitory v (ic50 v) := Classical.epsilon_spec h.exists
  exact fun I => ⟨fun hi => h.unique hi hsel, fun he => he ▸ hsel⟩

private theorem affine_ic50 {v : ℝ → ℝ} {N d c x : ℝ} (hN : 0 < N)
    (hd : 0 < d) (hc : 0 < c) (hx : x * c = d)
    (hv : ∀ I, 0 ≤ I → v I = N / (d + c * I)) :
    (∃! I, IsHalfInhibitory v I) ∧ ic50 v = x := by
  have hx' : x = d / c := (eq_div_iff hc.ne').2 hx
  have hpos : 0 < x := hx' ▸ div_pos hd hc
  have half (I : ℝ) (hi : 0 < I) : v I = v 0 / 2 ↔ I = x := by
    rw [hv I hi.le, hv 0 le_rfl, mul_zero, add_zero, div_div,
      div_eq_div_iff (by positivity) (by positivity), mul_right_inj' hN.ne', hx', eq_div_iff hc.ne']
    constructor <;> intro h <;> linarith [mul_comm I c]
  have hhalf : IsHalfInhibitory v x := ⟨hpos, (half x hpos).2 rfl⟩
  have hu : ∃! I, IsHalfInhibitory v I :=
    ⟨x, hhalf, fun I hi => (half I hi.1).1 hi.2⟩
  exact ⟨hu, ((ic50_spec hu x).1 hhalf).symm⟩

/-- Mixed inhibition weights the two reciprocal dissociation constants by Km and S. -/
theorem mixed_ic50 {S Ki Ki' : ℝ} (hs : 0 < S) (hK : 0 < Ki) (hK' : 0 < Ki') :
    (∃! I, IsHalfInhibitory (fun J => rate P S (J / Ki) (J / Ki')) I) ∧
    ic50 (fun I => rate P S (I / Ki) (I / Ki')) = (P.K_M + S) / (P.K_M / Ki + S / Ki') := by
  have hd := add_pos P.K_M_pos hs
  have hc := add_pos (div_pos P.K_M_pos hK) (div_pos hs hK')
  apply affine_ic50 (mul_pos (vmax_pos P) hs) hd hc (div_mul_cancel₀ _ hc.ne')
  intro I hi
  rw [mixed_rate P hs.le hi hK hK']
  ring

/-- Cheng–Prusoff for competitive inhibition. -/
theorem competitive_ic50 {S Ki : ℝ} (hs : 0 < S) (hK : 0 < Ki) :
    (∃! I, IsHalfInhibitory (fun J => rate P S (J / Ki) 0) I) ∧
    ic50 (fun I => rate P S (I / Ki) 0) = Ki * (1 + S / P.K_M) := by
  have hx : Ki * (1 + S / P.K_M) * (P.K_M / Ki) = P.K_M + S := by
    field_simp [P.K_M_pos.ne', hK.ne']
  apply affine_ic50 (mul_pos (vmax_pos P) hs) (add_pos P.K_M_pos hs) (div_pos P.K_M_pos hK) hx
  intro I hi
  rw [competitive_rate P hs.le hi hK]
  ring

/-- The competitive half-inhibition concentration exceeds the inhibition constant. -/
theorem competitive_ic50_gt_ki {S Ki : ℝ} (hs : 0 < S) (hK : 0 < Ki) :
    Ki < ic50 (fun I => rate P S (I / Ki) 0) := by
  rw [(competitive_ic50 P hs hK).2, mul_add, mul_one]
  exact lt_add_of_pos_right _ (mul_pos hK (div_pos hs P.K_M_pos))

/-- Equal affinity makes the half-inhibitory concentration independent of substrate. -/
theorem noncompetitive_ic50 {S Ki : ℝ} (hs : 0 < S) (hK : 0 < Ki) :
    (∃! I, IsHalfInhibitory (fun J => rate P S (J / Ki) (J / Ki)) I) ∧
    ic50 (fun I => rate P S (I / Ki) (I / Ki)) = Ki := by
  refine ⟨(mixed_ic50 P hs hK hK).1, ?_⟩
  rw [(mixed_ic50 P hs hK hK).2, ← add_div]
  field_simp [(add_pos P.K_M_pos hs).ne']

end

end FormalChem.Kinetics.EnzymeInhibition
