module

public import FormalChem.Kinetics.EnzymeInhibition

/-!
# Mixed inhibition and paired inhibitor plots

Segel, *Enzyme Kinetics* (1975), Ch. 3. The variables `a` and `b` are the
association constants of inhibitor binding to free E and to ES. Zero denotes
an absent binding interaction. The substrate dissociation constant `K` in the
rapid-equilibrium balance is independent of the QSSA parameters. The same
velocity formula specializes to the upstream QSSA assay at its Michaelis constant.

The plotted lines agree with transformed velocities at physical concentrations.
Their negative abscissae are intersections of affine extrapolations.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Biochemistry.EnzymeInhibitionKinetics

open Filter Topology
open FormalChem.Kinetics.EnzymeInhibition
open FormalChem.Biochemistry.QSSA (MMParams)

noncomputable section

/-- Velocity at free substrate S and free inhibitor I, with V = kcat times total enzyme. -/
def mixedVelocity (V K S I a b : ℝ) : ℝ :=
  V * S / (K * (1 + I * a) + S * (1 + I * b))

/-- Elimination of E, EI and ESI from conservation and the three mass-action
equilibria. Only ES contributes to turnover. The product equations include
zero inhibitor or substrate without dividing by a vanishing population. -/
theorem velocity_of_species_balance (c : Species) {Et kcat K S I Ki Ki' : ℝ}
    (hK : 0 < K) (hs : 0 ≤ S) (hi : 0 ≤ I) (hk : 0 < Ki) (hk' : 0 < Ki')
    (ht : c.e + c.es + c.ei + c.esi = Et) (hS : c.e * S = K * c.es)
    (hE : c.ei * Ki = c.e * I) (hES : c.esi * Ki' = c.es * I) :
    kcat * c.es = mixedVelocity (kcat * Et) K S I Ki⁻¹ Ki'⁻¹ := by
  have hd : 0 < K * (1 + I * Ki⁻¹) + S * (1 + I * Ki'⁻¹) := by positivity
  have hactive : c.es * (K * (1 + I * Ki⁻¹) + S * (1 + I * Ki'⁻¹)) = Et * S := by
    rw [← ht, (eq_div_iff hk.ne').2 hE, (eq_div_iff hk'.ne').2 hES]
    linear_combination -(1 + I / Ki) * hS
  exact (eq_div_iff hd.ne').2 (by linear_combination kcat * hactive)

/-- The mixed-inhibition velocity agrees with the rate law. -/
theorem mixedVelocity_eq_rate (P : MMParams) {S I a b : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedVelocity (vmax P) P.K_M S I a b = rate P S (I * a) (I * b) :=
  (rate_eq P hs (mul_nonneg hi ha) (mul_nonneg hi hb)).symm

/-- Michaelis-Menten form with apparent maximum V/α' and constant (α/α')K. -/
theorem mixed_apparent_parameters (V K S I a b : ℝ) (hi : 0 ≤ I) (hb : 0 ≤ b) :
    mixedVelocity V K S I a b =
      (V / (1 + I * b)) * S / (((1 + I * a) / (1 + I * b)) * K + S) := by
  have h : 0 < 1 + I * b := by positivity
  unfold mixedVelocity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ h.ne', div_div_div_cancel_right₀ h.ne']
  ring_nf

/-- Effective parameters for uncompetitive inhibition. -/
theorem uncompetitive_parameters (V K I b : ℝ) (hi : 0 ≤ I) (hb : 0 ≤ b) :
    ((1 + I * 0) / (1 + I * b)) * K = K / (1 + I * b) ∧
    (V / (1 + I * b)) / (K / (1 + I * b)) = V / K := by
  have h : 0 < 1 + I * b := by positivity
  exact ⟨by ring, div_div_div_cancel_right₀ h.ne' V K⟩

/-- Competitive specialization of the mixed rate. -/
theorem competitive_reduction (P : MMParams) {S I Ki : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (hk : 0 < Ki) :
    mixedVelocity (vmax P) P.K_M S I Ki⁻¹ 0 = rate P S (I / Ki) 0 := by
  rw [competitive_rate P hs hi hk]
  simp [mixedVelocity, div_eq_mul_inv]

/-- Noncompetitive specialization of the mixed rate. -/
theorem noncompetitive_reduction (P : MMParams) {S I Ki : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (hk : 0 < Ki) :
    mixedVelocity (vmax P) P.K_M S I Ki⁻¹ Ki⁻¹ =
      (vmax P / (1 + I / Ki)) * S / (P.K_M + S) := by
  rw [← noncompetitive_rate P hs hi hk, div_eq_mul_inv I Ki]
  exact mixedVelocity_eq_rate P hs hi (inv_nonneg.mpr hk.le) (inv_nonneg.mpr hk.le)

/-- Uncompetitive specialization of the mixed rate. -/
theorem uncompetitive_reduction (P : MMParams) {S I Ki' : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (hk' : 0 < Ki') :
    mixedVelocity (vmax P) P.K_M S I 0 Ki'⁻¹ =
      (vmax P / (1 + I / Ki')) * S / (P.K_M / (1 + I / Ki') + S) := by
  rw [← uncompetitive_rate P hs hi hk', mixedVelocity_eq_rate P hs hi le_rfl
    (inv_nonneg.mpr hk'.le)]
  simp [div_eq_mul_inv]

/-- Joint continuity in the two association constants, including absent sites. -/
theorem mixedVelocity_continuousAt (V : ℝ) {K S I a b : ℝ}
    (hK : 0 < K) (hs : 0 ≤ S) (hi : 0 ≤ I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousAt (fun p : ℝ × ℝ => mixedVelocity V K S I p.1 p.2) (a, b) := by
  have hd : 0 < K * (1 + I * a) + S * (1 + I * b) := by positivity
  unfold mixedVelocity
  fun_prop (disch := exact hd.ne')

private theorem tendsto_mixedVelocity {f g : ℝ → ℝ} {a b K S I : ℝ} (V : ℝ)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hK : 0 < K) (hs : 0 ≤ S) (hi : 0 ≤ I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun x => mixedVelocity V K S I (f x) (g x)) atTop (𝓝 (mixedVelocity V K S I a b)) := by
  have hd : 0 < K * (1 + I * a) + S * (1 + I * b) := by positivity
  unfold mixedVelocity
  exact tendsto_const_nhds.div
    (((hf.const_mul I).const_add 1).const_mul K |>.add
      (((hg.const_mul I).const_add 1).const_mul S)) hd.ne'

/-- Limiting velocity under competitive inhibition. -/
theorem competitive_limit (P : MMParams) {S I Ki : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (hk : 0 < Ki) :
    Tendsto (fun Ki' : ℝ => mixedVelocity (vmax P) P.K_M S I Ki⁻¹ Ki'⁻¹)
      atTop (𝓝 (rate P S (I / Ki) 0)) := by
  rw [← competitive_reduction P hs hi hk]
  exact tendsto_mixedVelocity (f := fun _ => Ki⁻¹) (g := fun x => x⁻¹) (vmax P)
    tendsto_const_nhds tendsto_inv_atTop_zero P.K_M_pos hs hi (inv_nonneg.mpr hk.le) le_rfl

/-- Limiting velocity under uncompetitive inhibition. -/
theorem uncompetitive_limit (P : MMParams) {S I Ki' : ℝ}
    (hs : 0 ≤ S) (hi : 0 ≤ I) (hk' : 0 < Ki') :
    Tendsto (fun Ki : ℝ => mixedVelocity (vmax P) P.K_M S I Ki⁻¹ Ki'⁻¹)
      atTop (𝓝 (rate P S 0 (I / Ki'))) := by
  have he := mixedVelocity_eq_rate P hs hi (a := 0) le_rfl (inv_nonneg.mpr hk'.le)
  simp only [mul_zero, ← div_eq_mul_inv] at he
  rw [← he]
  exact tendsto_mixedVelocity (f := fun x => x⁻¹) (g := fun _ => Ki'⁻¹) (vmax P)
    tendsto_inv_atTop_zero tendsto_const_nhds P.K_M_pos hs hi le_rfl (inv_nonneg.mpr hk'.le)

/-- The reciprocal substrate slope is Km/V for every inhibitor dose. -/
theorem uncompetitive_lineweaver_burk (V K I b : ℝ) {S : ℝ} (hV : 0 < V) (hs : 0 < S) :
    1 / mixedVelocity V K S I 0 b =
      reciprocalLine (K / V) (1 / V + (b / V) * I) (1 / S) := by
  unfold mixedVelocity reciprocalLine
  simp only [one_div, inv_div, mul_zero, add_zero, mul_one]
  field_simp

/-- The uncompetitive intercept increases strictly. -/
theorem uncompetitive_intercept_strictMono {V b : ℝ} (hV : 0 < V) (hb : 0 < b) :
    StrictMono (fun I : ℝ => 1 / V + (b / V) * I) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (div_pos hb hV)) _

/-- The two affine extrapolations, expressed to expose the substrate-dependent term. -/
def dixonLine (V K S a b I : ℝ) : ℝ := (K / S * (1 + I * a) + (1 + I * b)) / V

/-- Cornish–Bowden ordinate as a function of inhibitor concentration. -/
def cornishBowdenLine (V K S a b I : ℝ) : ℝ := (K * (1 + I * a) + S * (1 + I * b)) / V

/-- Coordinates of the inhibition plots. -/
theorem plot_coordinates {V K S : ℝ} (hV : 0 < V) (hs : 0 < S) (I a b : ℝ) :
    1 / mixedVelocity V K S I a b = dixonLine V K S a b I ∧
    S / mixedVelocity V K S I a b = cornishBowdenLine V K S a b I := by
  unfold mixedVelocity dixonLine cornishBowdenLine
  simp only [div_div_eq_mul_div]
  constructor <;> field_simp

/-- Affine equations of the inhibition plots. -/
theorem plot_affine_forms (V K S a b I : ℝ) :
    dixonLine V K S a b I =
      reciprocalLine ((K / S * a + b) / V) ((K / S + 1) / V) I ∧
    cornishBowdenLine V K S a b I =
      reciprocalLine ((K * a + S * b) / V) ((K + S) / V) I := by
  unfold dixonLine cornishBowdenLine reciprocalLine
  constructor <;> ring

private theorem dixon_eq_iff {V K S T : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hs : 0 < S) (ht : 0 < T) (hst : S ≠ T) (a b I : ℝ) :
    dixonLine V K S a b I = dixonLine V K T a b I ↔ 1 + I * a = 0 := by
  have hn : K / S ≠ K / T := fun h => hst (by
    have e := (div_eq_div_iff hs.ne' ht.ne').1 h
    exact (mul_left_cancel₀ hK.ne' e).symm)
  simp [dixonLine, div_left_inj₀ hV.ne', mul_eq_mul_right_iff, hn]

private theorem cornishBowden_eq_iff {V S T : ℝ} (hV : 0 < V) (hst : S ≠ T) (K a b I : ℝ) :
    cornishBowdenLine V K S a b I = cornishBowdenLine V K T a b I ↔ 1 + I * b = 0 := by
  simp [cornishBowdenLine, div_left_inj₀ hV.ne', mul_eq_mul_right_iff, hst]

private theorem factor_zero_iff {a : ℝ} (ha : a ≠ 0) (I : ℝ) :
    1 + I * a = 0 ↔ I = -a⁻¹ := by
  rw [← one_div, ← neg_div, eq_div_iff ha]
  constructor <;> intro h <;> linarith

/-- Distinct substrate concentrations give disjoint Dixon lines precisely for ES-only binding. -/
theorem dixon_parallel_iff {V K S T : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hs : 0 < S) (ht : 0 < T) (hst : S ≠ T) (a b : ℝ) :
    (∀ I, dixonLine V K S a b I ≠ dixonLine V K T a b I) ↔ a = 0 := by
  simp_rw [Ne, dixon_eq_iff hV hK hs ht hst]
  constructor
  · intro h
    by_contra ha
    exact h _ ((factor_zero_iff ha _).2 rfl)
  · rintro rfl
    simp

/-- Criterion for parallel Cornish–Bowden lines. -/
theorem cornishBowden_parallel_iff {V S T : ℝ} (hV : 0 < V)
    (hst : S ≠ T) (K a b : ℝ) :
    (∀ I, cornishBowdenLine V K S a b I ≠ cornishBowdenLine V K T a b I) ↔ b = 0 := by
  simp_rw [Ne, cornishBowden_eq_iff hV hst]
  constructor
  · intro h
    by_contra hb
    exact h _ ((factor_zero_iff hb _).2 rfl)
  · rintro rfl
    simp

/-- An arbitrary point lies on both Dixon lines iff it is the indicated point. -/
theorem dixon_intersection {V K S T Ki : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hs : 0 < S) (ht : 0 < T) (hst : S ≠ T) (hk : 0 < Ki) (b I y : ℝ) :
    (dixonLine V K S Ki⁻¹ b I = y ∧ dixonLine V K T Ki⁻¹ b I = y) ↔
      (I = -Ki ∧ y = (1 - Ki * b) / V) := by
  have hx := (dixon_eq_iff hV hK hs ht hst Ki⁻¹ b I).trans (factor_zero_iff (inv_ne_zero hk.ne') I)
  simp only [inv_inv] at hx
  have hy (U : ℝ) : dixonLine V K U Ki⁻¹ b (-Ki) = (1 - Ki * b) / V := by
    simp [dixonLine, hk.ne', sub_eq_add_neg]
  constructor
  · rintro ⟨h, h'⟩
    obtain rfl := hx.mp (h.trans h'.symm)
    exact ⟨rfl, h.symm.trans (hy _)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hy _, hy _⟩

/-- Common intersection of the Cornish–Bowden lines. -/
theorem cornishBowden_intersection {V S T Ki' : ℝ} (hV : 0 < V) (hst : S ≠ T)
    (hk' : 0 < Ki') (K a I y : ℝ) :
    (cornishBowdenLine V K S a Ki'⁻¹ I = y ∧ cornishBowdenLine V K T a Ki'⁻¹ I = y) ↔
      (I = -Ki' ∧ y = (K / V) * (1 - Ki' * a)) := by
  have hx := (cornishBowden_eq_iff hV hst K a Ki'⁻¹ I).trans (factor_zero_iff
    (inv_ne_zero hk'.ne') I)
  simp only [inv_inv] at hx
  have hy (U : ℝ) : cornishBowdenLine V K U a Ki'⁻¹ (-Ki') = (K / V) * (1 - Ki' * a) := by
    simp [cornishBowdenLine, hk'.ne', sub_eq_add_neg]
    ring
  constructor
  · rintro ⟨h, h'⟩
    obtain rfl := hx.mp (h.trans h'.symm)
    exact ⟨rfl, h.symm.trans (hy _)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hy _, hy _⟩

/-- Competitive and equal-affinity intercepts, and the sign test for unequal affinities. -/
theorem dixon_ordinate_signs {V Ki Ki' : ℝ} (hV : 0 < V) (hk : 0 < Ki) (hk' : 0 < Ki') :
    (1 - Ki * 0) / V = 1 / V ∧ (1 - Ki / Ki) / V = 0 ∧
    (0 < (1 - Ki / Ki') / V ↔ Ki < Ki') ∧ ((1 - Ki / Ki') / V < 0 ↔ Ki' < Ki) := by
  simp [hk.ne', div_pos_iff_of_pos_right hV, div_lt_iff₀ hV,
    div_lt_one hk', one_lt_div hk']

/-- No intersection for an absent binding interaction, otherwise minus its dissociation constant. -/
def bindingAbscissa (a : ℝ) : Option ℝ := if a = 0 then none else some (-a⁻¹)

private theorem bindingAbscissa_spec (a I : ℝ) :
    bindingAbscissa a = some I ↔ 1 + I * a = 0 := by
  by_cases h : a = 0
  · simp [bindingAbscissa, h]
  · rw [factor_zero_iff h]
    simp [bindingAbscissa, h, eq_comm]

/-- The abscissae encode all actual common points, including the two parallel cases. -/
theorem observed_abscissae {V K S T : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hs : 0 < S) (ht : 0 < T) (hst : S ≠ T) (a b : ℝ) (D C : Option ℝ) :
    ((∀ I, D = some I ↔ dixonLine V K S a b I = dixonLine V K T a b I) ∧
     (∀ I, C = some I ↔ cornishBowdenLine V K S a b I = cornishBowdenLine V K T a b I)) ↔
      (D = bindingAbscissa a ∧ C = bindingAbscissa b) := by
  simp_rw [dixon_eq_iff hV hK hs ht hst, cornishBowden_eq_iff hV hst,
    ← bindingAbscissa_spec]
  constructor
  · exact fun ⟨d, c⟩ => ⟨Option.ext d, Option.ext c⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Classification of inhibition mechanisms. -/
inductive Regime where
  | competitive | uncompetitive | noncompetitive | strictMixed

/-- The four binding patterns, expressed independently of plot geometry. -/
def hasRegime (a b : ℝ) : Regime → Prop
  | .competitive => 0 < a ∧ b = 0
  | .uncompetitive => a = 0 ∧ 0 < b
  | .noncompetitive => 0 < a ∧ a = b
  | .strictMixed => 0 < a ∧ 0 < b ∧ a ≠ b

/-- Read only parallelism and, for two intersections, equality of their abscissae. -/
def plotDiagnosis : Option ℝ → Option ℝ → Option Regime
  | some _, none => some .competitive
  | none, some _ => some .uncompetitive
  | some x, some y => if x = y then some .noncompetitive else some .strictMixed
  | none, none => none

/-- Convert an observed abscissa to an association constant, assigning zero to a parallel pair. -/
def recoveredAffinity : Option ℝ → ℝ
  | none => 0
  | some x => (-x)⁻¹

private theorem recovered_binding (a : ℝ) : recoveredAffinity (bindingAbscissa a) = a := by
  by_cases h : a = 0 <;> simp [bindingAbscissa, h, recoveredAffinity]

/-- Any observed Dixon and Cornish-Bowden crossing data recover both affinities and
identify exactly one physical regime whenever at least one interaction is present. -/
theorem classification_and_recovery {V K S T a b : ℝ} {D C : Option ℝ}
    (hV : 0 < V) (hK : 0 < K) (hs : 0 < S) (ht : 0 < T) (hst : S ≠ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (active : a ≠ 0 ∨ b ≠ 0)
    (dixon : ∀ I, D = some I ↔ dixonLine V K S a b I = dixonLine V K T a b I)
    (cb : ∀ I, C = some I ↔ cornishBowdenLine V K S a b I = cornishBowdenLine V K T a b I) :
    recoveredAffinity D = a ∧ recoveredAffinity C = b ∧
    (∃! r, hasRegime a b r ∧ plotDiagnosis D C = some r) := by
  obtain ⟨rfl, rfl⟩ := (observed_abscissae hV hK hs ht hst a b D C).mp ⟨dixon, cb⟩
  refine ⟨recovered_binding _, recovered_binding _, ?_⟩
  suffices ex : ∃ r, hasRegime a b r ∧
      plotDiagnosis (bindingAbscissa a) (bindingAbscissa b) = some r by
    obtain ⟨r, hr, hd⟩ := ex
    exact ⟨r, ⟨hr, hd⟩, fun _ h => Option.some.inj (h.2.symm.trans hd)⟩
  by_cases az : a = 0
  · have bz := active.resolve_left (not_not_intro az)
    exact ⟨.uncompetitive, ⟨az, lt_of_le_of_ne hb (Ne.symm bz)⟩,
      by simp [bindingAbscissa, az, bz, plotDiagnosis]⟩
  have ap := lt_of_le_of_ne ha (Ne.symm az)
  by_cases bz : b = 0
  · exact ⟨.competitive, ⟨ap, bz⟩, by simp [bindingAbscissa, az, bz, plotDiagnosis]⟩
  by_cases eq : a = b
  · exact ⟨.noncompetitive, ⟨ap, eq⟩, by simp [bindingAbscissa, eq, bz, plotDiagnosis]⟩
  · exact ⟨.strictMixed, ⟨ap, lt_of_le_of_ne hb (Ne.symm bz), eq⟩,
      by simp [bindingAbscissa, az, bz, plotDiagnosis, eq]⟩

end

end FormalChem.Biochemistry.EnzymeInhibitionKinetics
