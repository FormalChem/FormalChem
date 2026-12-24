module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.LinearTransportInterface
public import Chemlib.ChemicalEngineering.HeatExchangerLMTD

/-!
# Pinch targets from the shifted problem table

A sensible stream is parameterized by its lower temperature, its positive
temperature span and its duty (heat-capacity flow rate times span). Its heat
above a cut is obtained by clipping a linear temperature profile. Hot
temperatures are shifted down by the full minimum approach. Differences between
two cut inventories are precisely the entries of the interval energy balance.
Working at every cut includes the usual table of shifted stream endpoints.

The target cascade permits unrestricted downhill heat routing. For the network
lower bound, each process match has two affine temperature profiles, equal heat
duty and the specified approach at both terminals. A network may subdivide
streams into as many such matches and utility contacts as needed.

The utility targets are weakly increasing in the approach. Network area need
not decrease: even with fixed process data and fixed coefficients, increasing
the approach can replace process recovery with more area-intensive utility
service. At approach 1/4 a feasible network has area 28. At approach 1/2
every feasible network has area at least 100/3 from utility service alone.
Within the displayed train family, area decreases weakly between approaches
0 < d < e < 1 exactly when 100*d*e <= 1.
For an individual exchanger the exact comparison uses duty, coefficient and
actual logarithmic mean driving force. The cascade alone specifies no area.

## ModelAssumptions

- **Premise structure**: `PinchNetworkAssumptions` checks allowed contacts and exchanger data.
- **Physical idealizations**: Each match has affine sensible profiles and a common positive U.
- **Validity regime**: Positive approach, absolute temperatures and active duties.
- **Failure modes**: Forbidden contacts can prevent attainment of cascade targets.
- **Regime-independent results**: Cut balances still bound both utilities.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.PinchAnalysis

noncomputable section

open Chemlib.ChemicalEngineering.HeatExchangerLMTD (logMean requiredArea)

/-- Process stream with a temperature interval and heat duty. -/
structure Stream where
  /-- Lower stream temperature. -/
  low : ℝ
  /-- Temperature span. -/
  span : ℝ
  /-- Total heat duty. -/
  duty : ℝ
  span_pos : 0 < span
  duty_nonneg : 0 ≤ duty

/-- Clamp the normalized temperature span to the unit interval. -/
def fraction (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Stream duty above a cut. -/
def Stream.above (s : Stream) (t : ℝ) : ℝ :=
  s.duty * fraction ((s.low + s.span - t) / s.span)

/-- Aggregate duty above a cut. -/
def inventory (ss : List Stream) (t : ℝ) : ℝ := (ss.map (fun s => s.above t)).sum

/-- Total duty of a stream family. -/
def total (ss : List Stream) : ℝ := (ss.map Stream.duty).sum

private theorem fraction_bounds (x : ℝ) : 0 ≤ fraction x ∧ fraction x ≤ 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private theorem inventory_bounds (ss : List Stream) (t : ℝ) :
    0 ≤ inventory ss t ∧ inventory ss t ≤ total ss := by
  induction ss with
  | nil => simp [inventory, total]
  | cons s ss ih =>
    obtain ⟨ha, hb⟩ := fraction_bounds ((s.low + s.span - t) / s.span)
    simpa [inventory, total, Stream.above] using And.intro
      (add_nonneg (mul_nonneg s.duty_nonneg ha) ih.1)
      (add_le_add (show s.duty * _ ≤ s.duty by simpa using
          (mul_le_mul_of_nonneg_left hb s.duty_nonneg)) ih.2)

private theorem inventory_antitone (ss : List Stream) : Antitone (inventory ss) := by
  intro a b hab
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    apply add_le_add _ ih
    apply mul_le_mul_of_nonneg_left _ s.duty_nonneg
    exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_left hab _) s.span_pos.le))

private theorem inventory_continuous (ss : List Stream) : Continuous (inventory ss) := by
  induction ss with
  | nil => exact continuous_const
  | cons s ss ih =>
    apply Continuous.add _ ih
    unfold Stream.above fraction
    fun_prop

/-- A match is oriented by cumulative exchanged heat, from the low terminal
to the high terminal on both sides. Terminal feasibility controls every cut. -/
structure Match (d : ℝ) where
  /-- Hot side of the match. -/
  hot : Stream
  /-- Cold side of the match. -/
  cold : Stream
  balance : hot.duty = cold.duty
  low_approach : cold.low + d ≤ hot.low
  high_approach : cold.low + cold.span + d ≤ hot.low + hot.span

/-- Shifted hot duty dominates matched cold duty. -/
theorem shifted_match_dominance {d : ℝ} (m : Match d) (t : ℝ) :
    m.cold.above t ≤ m.hot.above (t + d) := by
  unfold Stream.above
  rw [m.balance]
  apply mul_le_mul_of_nonneg_left _ m.cold.duty_nonneg
  let r := fraction ((m.cold.low + m.cold.span - t) / m.cold.span)
  have hr := fraction_bounds ((m.cold.low + m.cold.span - t) / m.cold.span)
  change r ≤ _
  by_cases h : m.cold.low + m.cold.span ≤ t
  · have hz := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) m.cold.span_pos.le
    have he : r = 0 := max_eq_left ((min_le_right ..).trans hz)
    exact he ▸ (fraction_bounds _).1
  · have hn := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) m.cold.span_pos.le
    have hcut : r * m.cold.span ≤ m.cold.low + m.cold.span - t :=
      (le_div_iff₀ m.cold.span_pos).mp (max_le hn (min_le_right ..))
    have hlow := mul_nonneg hr.1 (sub_nonneg.mpr m.low_approach)
    have hhigh := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr m.high_approach)
    exact le_trans (le_min hr.2 ((le_div_iff₀ m.hot.span_pos).mpr (by
      change 0 ≤ r * _ at hlow
      change 0 ≤ (1 - r) * _ at hhigh
      nlinarith))) (le_max_right ..)

/-- Hot and cold streams with temperature bounds. -/
structure Problem where
  /-- Hot process streams. -/
  hot : List Stream
  /-- Cold process streams. -/
  cold : List Stream
  /-- Lower temperature bound. -/
  bottom : ℝ
  /-- Upper temperature bound. -/
  top : ℝ
  ordered : bottom ≤ top

/-- Temperature cuts considered in the cascade. -/
def Problem.cuts (p : Problem) := Set.Icc p.bottom p.top

/-- Net heat available above a shifted cut. -/
def surplus (p : Problem) (d t : ℝ) := inventory p.hot (t + d) - inventory p.cold t

/-- Minimum external heating target. -/
def hotTarget (p : Problem) (d : ℝ) := sSup ((fun t => -surplus p d t) '' p.cuts)

/-- Minimum external cooling target. -/
def coldTarget (p : Problem) (d : ℝ) := hotTarget p d + (total p.hot - total p.cold)

/-- Heat remaining at a cut after adding hot utility. -/
def residual (p : Problem) (d q t : ℝ) := q + surplus p d t

/-- A temperature cut attaining the pinch. -/
def IsPinch (p : Problem) (d t : ℝ) := t ∈ p.cuts ∧ ∀ u ∈ p.cuts, surplus p d t ≤ surplus p d u

private theorem greatest_deficit (p : Problem) (d : ℝ) :
    IsGreatest ((fun t => -surplus p d t) '' p.cuts) (hotTarget p d) := by
  have hc : Continuous (fun t => -surplus p d t) :=
    (((inventory_continuous p.hot).comp (continuous_id.add continuous_const)).sub
      (inventory_continuous p.cold)).neg
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr p.ordered)
    hc.continuousOn
  have hg : IsGreatest ((fun u => -surplus p d u) '' p.cuts) (-surplus p d t) :=
    ⟨⟨t, ht, rfl⟩, fun _ ⟨u, hu, he⟩ => he ▸ hm hu⟩
  unfold hotTarget
  rw [hg.csSup_eq]
  exact hg

/-- Heat entering the colder cut equals the incoming residual plus the hot
heat released minus the cold heat absorbed in the intervening interval. -/
theorem interval_energy_balance (p : Problem) (d q upper lower : ℝ) :
    residual p d q lower = residual p d q upper +
      (inventory p.hot (lower + d) - inventory p.hot (upper + d)) -
      (inventory p.cold lower - inventory p.cold upper) := by
  unfold residual surplus
  ring

/-- Extremal characterizations of the utility targets. -/
theorem utility_targets_extrema (p : Problem) (d : ℝ) :
    ∃ t ∈ p.cuts, hotTarget p d = -surplus p d t ∧
      coldTarget p d = (total p.hot - total p.cold) - surplus p d t ∧
      ∀ u ∈ p.cuts, surplus p d t ≤ surplus p d u := by
  obtain ⟨⟨t, ht, he⟩, hub⟩ := greatest_deficit p d
  refine ⟨t, ht, he.symm, by rw [coldTarget, ← he]; ring, fun u hu => ?_⟩
  have := hub (Set.mem_image_of_mem (fun u => -surplus p d u) hu)
  linarith

/-- Criterion for a feasible heat cascade. -/
theorem feasible_cascade_iff (p : Problem) (d q : ℝ) :
    (∀ t ∈ p.cuts, 0 ≤ residual p d q t) ↔ hotTarget p d ≤ q := by
  obtain ⟨t, ht, he, _, hm⟩ := utility_targets_extrema p d
  constructor
  · intro h
    have := h t ht
    unfold residual at this
    linarith
  · intro h u hu
    unfold residual
    linarith [hm u hu]

/-- A pinch is exactly a cut with zero residual. -/
theorem pinch_iff_zero_residual (p : Problem) (d t : ℝ) (ht : t ∈ p.cuts) :
    IsPinch p d t ↔ residual p d (hotTarget p d) t = 0 := by
  obtain ⟨u, hu, he, _, hm⟩ := utility_targets_extrema p d
  unfold residual
  constructor
  · rintro ⟨_, h⟩
    linarith [h u hu, hm t ht]
  · intro h
    exact ⟨ht, fun v hv => by linarith [hm v hv]⟩

/-- A subcascade balances each pair of cuts and carries nonnegative heat. -/
def CascadeOn (p : Problem) (d : ℝ) (s : Set ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ t ∈ s, 0 ≤ r t) ∧ ∀ t ∈ s, ∀ u ∈ s, r u - r t = surplus p d u - surplus p d t

/-- Both restrictions exist. Any independently balanced subcascades with a
zero boundary duty glue to the optimal cascade (also at an endpoint pinch). -/
theorem pinch_subcascades (p : Problem) (d t : ℝ) (hp : IsPinch p d t) :
    let a := Set.Icc t p.top
    let b := Set.Icc p.bottom t
    let r := residual p d (hotTarget p d)
    CascadeOn p d a r ∧ CascadeOn p d b r ∧
      ∀ ra rb, CascadeOn p d a ra → CascadeOn p d b rb → ra t = 0 → rb t = 0 →
        ∀ u ∈ p.cuts, (if t ≤ u then ra u else rb u) = r u := by
  dsimp only
  have hz := (pinch_iff_zero_residual p d t hp.1).mp hp
  have restrictCascade (s : Set ℝ) (hs : s ⊆ p.cuts) :
      CascadeOn p d s (residual p d (hotTarget p d)) := by
    exact ⟨fun u hu => (feasible_cascade_iff ..).2 le_rfl u (hs hu),
      fun _ _ _ _ => by unfold residual; ring⟩
  refine ⟨restrictCascade _ (Set.Icc_subset_Icc_left hp.1.1),
    restrictCascade _ (Set.Icc_subset_Icc_right hp.1.2), ?_⟩
  intro ra rb ha hb za zb u hu
  unfold residual at hz ⊢
  split_ifs with h
  · linarith [ha.2 t ⟨le_rfl, hp.1.2⟩ u ⟨h, hu.2⟩]
  · linarith [hb.2 t ⟨hp.1.1, le_rfl⟩ u ⟨hu.1, le_of_not_ge h⟩]

/-- Utility lists describe process-side temperature profiles. The two cut
balances permit arbitrary stream splitting and mixing at equal temperature.
The total balances are the corresponding whole-stream energy inventories. -/
structure Network (p : Problem) (d : ℝ) where
  /-- Process heat exchangers. -/
  exchangers : List (Match d)
  /-- Streams receiving hot utility. -/
  heated : List Stream
  /-- Streams receiving cold utility. -/
  cooled : List Stream
  hot_cut : ∀ t, inventory p.hot (t + d) =
    inventory (exchangers.map Match.hot) (t + d) + inventory cooled (t + d)
  cold_cut : ∀ t, inventory p.cold t = inventory (exchangers.map Match.cold) t + inventory heated t
  hot_total : total p.hot = total (exchangers.map Match.hot) + total cooled
  cold_total : total p.cold = total (exchangers.map Match.cold) + total heated

/-- Heat exchanged across a pinch. -/
def crossing {p : Problem} {d : ℝ} (n : Network p d) (t : ℝ) :=
  inventory (n.exchangers.map Match.hot) (t + d) - inventory (n.exchangers.map Match.cold) t

/-- External heating below the pinch. -/
def heatingBelow {p : Problem} {d : ℝ} (n : Network p d) (t : ℝ) :=
  total n.heated - inventory n.heated t

/-- External cooling above the pinch. -/
def coolingAbove {p : Problem} {d : ℝ} (n : Network p d) (t : ℝ) := inventory n.cooled (t + d)

private theorem match_facts {d : ℝ} (ms : List (Match d)) (t : ℝ) :
    inventory (ms.map Match.cold) t ≤ inventory (ms.map Match.hot) (t + d) ∧
      total (ms.map Match.hot) = total (ms.map Match.cold) := by
  induction ms with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons m ms ih => exact ⟨add_le_add (shifted_match_dominance m t) ih.1,
      congrArg₂ (· + ·) m.balance ih.2⟩

private theorem violations_nonneg {p : Problem} {d : ℝ} (n : Network p d) (t : ℝ) :
    0 ≤ crossing n t ∧ 0 ≤ coolingAbove n t ∧ 0 ≤ heatingBelow n t :=
  ⟨sub_nonneg.mpr (match_facts n.exchangers t).1, (inventory_bounds ..).1,
    sub_nonneg.mpr (inventory_bounds ..).2⟩

/-- Every unit of each violation adds one unit to each utility target.
Simultaneous violations add, with all three terms measured at the same pinch. -/
theorem pinch_utility_penalty {p : Problem} {d t : ℝ} (n : Network p d) (hp : IsPinch p d t) :
    let penalty := crossing n t + coolingAbove n t + heatingBelow n t
    total n.heated = hotTarget p d + penalty ∧ total n.cooled = coldTarget p d + penalty := by
  have hz := (pinch_iff_zero_residual p d t hp.1).mp hp
  unfold residual surplus at hz
  dsimp [crossing, coolingAbove, heatingBelow, coldTarget]
  constructor <;> linarith [n.hot_cut t, n.cold_cut t, n.hot_total, n.cold_total,
    (match_facts n.exchangers t).2]

/-- Utility targets bound the demands of every feasible network. -/
theorem network_utility_lower_bounds {p : Problem} {d : ℝ} (n : Network p d) :
    hotTarget p d ≤ total n.heated ∧ coldTarget p d ≤ total n.cooled := by
  obtain ⟨t, ht, _, _, hm⟩ := utility_targets_extrema p d
  obtain ⟨h, c⟩ := pinch_utility_penalty n (show IsPinch p d t from ⟨ht, hm⟩)
  obtain ⟨hx, ha, hb⟩ := violations_nonneg n t
  constructor <;> linarith

/-- The pinch rules characterize utility optimality. -/
theorem optimal_iff_pinch_rules {p : Problem} {d t : ℝ} (n : Network p d) (hp : IsPinch p d t) :
    (total n.heated = hotTarget p d ∨ total n.cooled = coldTarget p d) ↔
      crossing n t = 0 ∧ coolingAbove n t = 0 ∧ heatingBelow n t = 0 := by
  obtain ⟨h, c⟩ := pinch_utility_penalty n hp
  obtain ⟨hx, ha, hb⟩ := violations_nonneg n t
  constructor
  · rintro (he | he) <;> exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, a, b⟩
    exact Or.inl (by linarith)

/-- Compare shifts on a common cut range covering both shifted stream sets. -/
theorem utilities_mono_approach (p : Problem) {d e : ℝ} (h : d ≤ e) :
    hotTarget p d ≤ hotTarget p e ∧ coldTarget p d ≤ coldTarget p e := by
  obtain ⟨t, ht, he, _, _⟩ := utility_targets_extrema p d
  have hb := (greatest_deficit p e).2 (Set.mem_image_of_mem (fun u => -surplus p e u) ht)
  have ha := inventory_antitone p.hot ((show t + d ≤ t + e by linarith))
  change -surplus p e t ≤ hotTarget p e at hb
  unfold surplus at he hb
  have hhot : hotTarget p d ≤ hotTarget p e := by linarith
  exact ⟨hhot, add_le_add_left hhot _⟩

private theorem above_below_low (s : Stream) {t : ℝ} (ht : t ≤ s.low) :
    s.above t = s.duty := by
  have h : 1 ≤ (s.low + s.span - t) / s.span := (le_div_iff₀ s.span_pos).mpr (by linarith)
  simp [Stream.above, fraction, min_eq_left h]

private theorem above_past_high (s : Stream) {t : ℝ} (ht : s.low + s.span ≤ t) :
    s.above t = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) s.span_pos.le
  simp [Stream.above, fraction, max_eq_left ((min_le_right 1 _).trans h)]

private theorem above_inside (s : Stream) {t : ℝ} (ha : s.low ≤ t) (hb : t ≤ s.low + s.span) :
    s.above t = s.duty * ((s.low + s.span - t) / s.span) := by
  have h : (s.low + s.span - t) / s.span ≤ 1 := (div_le_iff₀ s.span_pos).mpr (by linarith)
  simp [Stream.above, fraction, min_eq_right h,
    max_eq_right (div_nonneg (sub_nonneg.mpr hb) s.span_pos.le)]

/-- An interval has no stream endpoint in its interior. -/
def OnePiece (s : Stream) (a b : ℝ) : Prop :=
  b ≤ s.low ∨ (s.low ≤ a ∧ b ≤ s.low + s.span) ∨ s.low + s.span ≤ a

private theorem inventory_affine (ss : List Stream) {a b z : ℝ} (hab : a ≤ b)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ s ∈ ss, OnePiece s a b) :
    inventory ss ((1 - z) * a + z * b) = (1 - z) * inventory ss a + z * inventory ss b := by
  have hl : a ≤ (1 - z) * a + z * b := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hab)]
  have hu : (1 - z) * a + z * b ≤ b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hab)]
  induction ss with
  | nil => simp [inventory]
  | cons s ss ih =>
    have h := ih (fun x hx => hs x (List.mem_cons_of_mem s hx))
    have he : s.above ((1 - z) * a + z * b) = (1 - z) * s.above a + z * s.above b := by
      rcases hs s List.mem_cons_self with h | ⟨h, k⟩ | h
      · rw [above_below_low s (hu.trans h), above_below_low s (hab.trans h), above_below_low s h]
        ring
      · rw [above_inside s (h.trans hl) (hu.trans k), above_inside s h (hab.trans k),
          above_inside s (h.trans hab) k]
        ring
      · rw [above_past_high s (h.trans hl), above_past_high s h, above_past_high s (h.trans hab)]
        ring
    change s.above _ + inventory ss _ = (1 - z) * (s.above a + inventory ss a) +
      z * (s.above b + inventory ss b)
    rw [he, h]
    ring

/-- A finite table covers the shifted temperature range with intervals whose
interiors have constant active heat capacities. Order or duplication of the
interval records does not affect the endpoint criterion. -/
structure ProblemTable (p : Problem) (d : ℝ) where
  /-- Temperature intervals of the problem table. -/
  intervals : List (ℝ × ℝ)
  inside : ∀ i ∈ intervals, i.1 ∈ p.cuts ∧ i.2 ∈ p.cuts
  cover : ∀ t ∈ p.cuts, ∃ i ∈ intervals, i.1 ≤ t ∧ t ≤ i.2
  hot_piece : ∀ i ∈ intervals, ∀ s ∈ p.hot, OnePiece s (i.1 + d) (i.2 + d)
  cold_piece : ∀ i ∈ intervals, ∀ s ∈ p.cold, OnePiece s i.1 i.2

/-- Finite table criterion for cascade feasibility. -/
theorem problem_table_feasible_iff {p : Problem} {d : ℝ} (table : ProblemTable p d) (q : ℝ) :
    hotTarget p d ≤ q ↔ ∀ i ∈ table.intervals,
      0 ≤ residual p d q i.1 ∧ 0 ≤ residual p d q i.2 := by
  rw [← feasible_cascade_iff]
  constructor
  · exact fun h i hi => ⟨h _ (table.inside i hi).1, h _ (table.inside i hi).2⟩
  · intro h t ht
    obtain ⟨⟨a, b⟩, hi, ha, hb⟩ := table.cover t ht
    change a ≤ t at ha
    change t ≤ b at hb
    obtain ⟨h1, h2⟩ := h (a, b) hi
    change 0 ≤ residual p d q a at h1
    change 0 ≤ residual p d q b at h2
    rcases eq_or_lt_of_le (ha.trans hb) with he | he
    · exact (ha.antisymm (he ▸ hb)) ▸ h1
    let z := (t - a) / (b - a)
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ha) (by linarith),
      (div_le_iff₀ (by linarith : 0 < b - a)).mpr (by linarith)⟩
    have ht' : (1 - z) * a + z * b = t := calc
      _ = a + z * (b - a) := by ring
      _ = t := by rw [show z * (b - a) = t - a from div_mul_cancel₀ _ (sub_ne_zero.mpr
        he.ne')]; ring
    have ht'' : (1 - z) * (a + d) + z * (b + d) = t + d := calc
      _ = (1 - z) * a + z * b + d := by ring
      _ = t + d := by rw [ht']
    have hc := inventory_affine p.cold he.le hz (table.cold_piece (a, b) hi)
    have hh := inventory_affine p.hot (show a + d ≤ b + d by linarith) hz (table.hot_piece (a,
      b) hi)
    rw [ht'] at hc
    rw [ht''] at hh
    have hpos := add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) h1) (mul_nonneg hz.1 h2)
    unfold residual surplus at hpos ⊢
    rw [hh, hc]
    linarith only [hpos]

private def unitStream (a w : ℝ) (hw : 0 < w) : Stream := ⟨a, w, w, hw, hw.le⟩

private theorem unit_above (a w t : ℝ) (hw : 0 < w) :
    (unitStream a w hw).above t = max 0 (a + w - t) - max 0 (a - t) := by
  rcases le_or_gt t a with h | h
  · rw [above_below_low _ h, max_eq_right (by linarith : 0 ≤ a + w - t),
      max_eq_right (sub_nonneg.mpr h)]
    change w = _
    ring
  · rw [max_eq_left (sub_nonpos.mpr h.le), sub_zero]
    rcases le_or_gt t (a + w) with k | k
    · rw [max_eq_right (sub_nonneg.mpr k), above_inside _ h.le k]
      change w * ((a + w - t) / w) = _
      field_simp
    · rw [above_past_high _ k.le, max_eq_left (sub_nonpos.mpr k.le)]

/-- Both unit-capacity process streams traverse the interval from 4 to 5. -/
@[no_expose] def balancedPair : Problem :=
  ⟨[unitStream 4 1 (by norm_num)], [unitStream 4 1 (by norm_num)], 2, 7, by norm_num⟩

private def trainMatch (d : ℝ) (hd : d < 1) : Match d where
  hot := unitStream (4 + d) (1 - d) (by linarith)
  cold := unitStream 4 (1 - d) (by linarith)
  balance := rfl
  low_approach := le_rfl
  high_approach := by dsimp [unitStream]; linarith

private def train (d : ℝ) (hd : 0 < d) (h1 : d < 1) : Network balancedPair d where
  exchangers := [trainMatch d h1]
  heated := [unitStream (5 - d) d hd]
  cooled := [unitStream 4 d hd]
  hot_cut := by
    intro t
    simp [inventory, balancedPair, trainMatch, unit_above,
      show 4 + d + (1 - d) = 4 + 1 by ring]
  cold_cut := by
    intro t
    simp [inventory, balancedPair, trainMatch, unit_above,
      show (5:ℝ) - d + d = 4 + 1 by ring, show (4:ℝ) + (1 - d) = 5 - d by ring]
  hot_total := by simp [total, balancedPair, trainMatch, unitStream]
  cold_total := by simp [total, balancedPair, trainMatch, unitStream]

/-- In the balanced train the recovery exchanger has terminal gaps d and d.
The heating utility enters at 7 and exits at 7-d; the cooling utility enters
at 2 and exits at 2+d. Both have unit heat-capacity flow and both utility
exchangers have terminal gaps 2 and 2. All three coefficients stay fixed. -/
def trainArea (d : ℝ) := requiredArea (1 - d) 1 d d +
  requiredArea d (1 / 100) 2 2 + requiredArea d (1 / 100) 2 2

/-- Size each actual process match at coefficient 1 and each utility exchanger
at coefficient 1/100, with capacity-matched utilities supplied at 7 and 2. -/
def installedTrainArea {d : ℝ} (n : Network balancedPair d) :=
  (n.exchangers.map (fun m => requiredArea m.hot.duty 1
    (m.hot.low - m.cold.low) (m.hot.low + m.hot.span - (m.cold.low + m.cold.span)))).sum +
  (n.heated.map (fun s => requiredArea s.duty (1 / 100)
    (7 - (s.low + s.span)) (7 - (s.low + s.span)))).sum +
  (n.cooled.map (fun s => requiredArea s.duty (1 / 100) (s.low - 2) (s.low - 2))).sum

/-- Utility targets for a balanced stream pair. -/
theorem balanced_pair_targets {d : ℝ} (hd : 0 < d) (h1 : d < 1) :
    hotTarget balancedPair d = d ∧ coldTarget balancedPair d = d ∧
      ∃ n : Network balancedPair d, total n.heated = d ∧ total n.cooled = d ∧
        installedTrainArea n = trainArea d := by
  let n := train d hd h1
  have hn : total n.heated = d ∧ total n.cooled = d := by simp [n, train, total, unitStream]
  have hub := (network_utility_lower_bounds n).1.trans hn.1.le
  have hl := (greatest_deficit balancedPair d).2
    (Set.mem_image_of_mem (fun u => -surplus balancedPair d u)
      (show (4 : ℝ) ∈ balancedPair.cuts by norm_num [balancedPair, Problem.cuts]))
  change -surplus balancedPair d 4 ≤ hotTarget balancedPair d at hl
  have he : surplus balancedPair d 4 = -d := by
    norm_num [surplus, balancedPair, inventory, unit_above]
    rw [show (5:ℝ) - (4 + d) = 1 - d by ring, max_eq_right (sub_nonneg.mpr h1.le),
      max_eq_left (neg_nonpos.mpr hd.le)]
    ring
  have hot := le_antisymm hub (by linarith)
  refine ⟨hot, by rw [coldTarget, hot]; simp [balancedPair], n, hn.1, hn.2, ?_⟩
  simp [n, installedTrainArea, trainArea, train, trainMatch, unitStream]
  norm_num

/-- Exact condition for a change in duty and driving force to reduce area. -/
theorem area_comparison_iff {q r u v x y z w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hl : 0 < logMean x y) (hk : 0 < logMean z w) :
    requiredArea r v z w ≤ requiredArea q u x y ↔ r * (u * logMean x y) ≤ q * (v * logMean z w) :=
  div_le_div_iff₀ (mul_pos hv hk) (mul_pos hu hl)

/-- Full duty above 4 and zero duty above 5 locate a positive-duty segment. -/
private theorem stream_endpoints {s : Stream} (hq : 0 < s.duty)
    (hl : s.above 4 = s.duty) (hu : s.above 5 = 0) :
    4 ≤ s.low ∧ s.low + s.span ≤ 5 := by
  constructor
  · by_contra! h
    have hr : (s.low + s.span - 4) / s.span < 1 := (div_lt_iff₀ s.span_pos).2 (by linarith)
    have hf : fraction ((s.low + s.span - 4) / s.span) < 1 :=
      max_lt (by norm_num) ((min_le_right ..).trans_lt hr)
    exact (mul_lt_of_lt_one_right hq hf).ne hl
  · by_contra! h
    have hr := div_pos (sub_pos.mpr h) s.span_pos
    have hf : 0 < fraction ((s.low + s.span - 5) / s.span) :=
      (lt_min (by norm_num) hr).trans_le (le_max_right ..)
    exact (mul_pos hq hf).ne' hu

private theorem utility_area_bound (ss : List Stream) (gap : Stream → ℝ)
    (hg : ∀ s : Stream, 4 ≤ s.low → s.low + s.span ≤ 5 → 0 < gap s ∧ gap s ≤ 3)
    (hl : inventory ss 4 = total ss) (hu : inventory ss 5 = 0) :
    total ss * (100 / 3) ≤
      (ss.map (fun s => requiredArea s.duty (1 / 100) (gap s) (gap s))).sum := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    change s.above 4 + inventory ss 4 = s.duty + total ss at hl
    change s.above 5 + inventory ss 5 = 0 at hu
    have h4 : s.above 4 ≤ s.duty := by
      simpa [Stream.above] using mul_le_mul_of_nonneg_left (fraction_bounds _).2 s.duty_nonneg
    have h5 : 0 ≤ s.above 5 := mul_nonneg s.duty_nonneg (fraction_bounds _).1
    have tail4 := (inventory_bounds ss 4).2
    have tail5 := (inventory_bounds ss 5).1
    have ht := ih (by linarith) (by linarith)
    change (s.duty + total ss) * _ ≤ _ + _
    rw [add_mul]
    apply add_le_add _ ht
    rcases s.duty_nonneg.eq_or_lt with hz | hq
    · simp [← hz, requiredArea]
    obtain ⟨ha, hb⟩ := stream_endpoints hq
      (by linarith) (by linarith)
    obtain ⟨hp, hm⟩ := hg s ha hb
    simp only [requiredArea, logMean, ite_true]
    calc
      _ = s.duty / ((1 / 100) * 3) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left s.duty_nonneg (by positivity)
        (mul_le_mul_of_nonneg_left hm (by norm_num))

private theorem half_approach_area_bound (n : Network balancedPair (1 / 2)) :
    100 / 3 ≤ installedTrainArea n := by
  -- At the two endpoints the combined process and utility inventories attain
  -- their upper and lower bounds, so each utility inventory does too.
  have endpoints (ms us : List Stream) (ht : total balancedPair.cold = total ms + total us)
      (cut : ∀ t, inventory balancedPair.cold t = inventory ms t + inventory us t) :
      inventory us 4 = total us ∧ inventory us 5 = 0 := by
    have hl := cut 4
    have hu := cut 5
    rw [show inventory balancedPair.cold 4 = 1 by norm_num [balancedPair, inventory,
      unit_above]] at hl
    rw [show inventory balancedPair.cold 5 = 0 by norm_num [balancedPair, inventory,
      unit_above]] at hu
    rw [show total balancedPair.cold = 1 by norm_num [balancedPair, total, unitStream]] at ht
    constructor
    · linarith [(inventory_bounds ms 4).2, (inventory_bounds us 4).2]
    · linarith [(inventory_bounds ms 5).1, (inventory_bounds us 5).1]
  have heated := endpoints _ _ n.cold_total n.cold_cut
  have cooled := endpoints _ _ n.hot_total (fun t => by
    simpa [balancedPair] using n.hot_cut (t - 1 / 2))
  have heatArea := utility_area_bound n.heated (fun s => 7 - (s.low + s.span))
    (fun s ha hb => ⟨by linarith, by linarith [s.span_pos]⟩) heated.1 heated.2
  have coolArea := utility_area_bound n.cooled (fun s => s.low - 2)
    (fun s ha hb => ⟨by linarith, by linarith [s.span_pos]⟩) cooled.1 cooled.2
  have ⟨heating, cooling⟩ := network_utility_lower_bounds n
  obtain ⟨hh, hc, _⟩ := balanced_pair_targets (d := 1 / 2) (by norm_num) (by norm_num)
  rw [hh] at heating
  rw [hc] at cooling
  unfold installedTrainArea
  suffices h : 0 ≤ (n.exchangers.map (fun m => requiredArea m.hot.duty 1
      (m.hot.low - m.cold.low) (m.hot.low + m.hot.span - (m.cold.low + m.cold.span)))).sum by
    linarith only [h, heatArea, coolArea, heating, cooling]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  have hx : 0 < m.hot.low - m.cold.low := by linarith [m.low_approach]
  have hy : 0 < m.hot.low + m.hot.span - (m.cold.low + m.cold.span) := by
    linarith [m.high_approach]
  have hm := Chemlib.ChemicalEngineering.HeatExchangerLMTD.geom_le_logMean hx hy
  exact div_nonneg m.hot.duty_nonneg (mul_nonneg zero_le_one ((Real.sqrt_nonneg _).trans hm))

/-- A feasible quarter-approach train lies strictly below a uniform area
bound for all half-approach networks. The final equivalence concerns the
specified train family at arbitrary approaches. -/
theorem network_area_counterexample :
    (1 / 4 : ℝ) < 1 / 2 ∧ hotTarget balancedPair (1 / 4) = 1 / 4 ∧
      hotTarget balancedPair (1 / 2) = 1 / 2 ∧ trainArea (1 / 4) = 28 ∧
      trainArea (1 / 2) = 51 ∧ trainArea (1 / 4) < trainArea (1 / 2) ∧
      (∃ n : Network balancedPair (1 / 4), installedTrainArea n = 28) ∧
      (28 : ℝ) < 100 / 3 ∧ (∀ n : Network balancedPair (1 / 2), 100 / 3 ≤ installedTrainArea n) ∧
      ∀ d e : ℝ, 0 < d → d < e → e < 1 → (trainArea e ≤ trainArea d ↔ 100 * d * e ≤ 1) := by
  refine ⟨by norm_num, (balanced_pair_targets (by norm_num) (by norm_num)).1,
    (balanced_pair_targets (by norm_num) (by norm_num)).1, ?_⟩
  refine ⟨by norm_num [trainArea, requiredArea, logMean],
    by norm_num [trainArea, requiredArea, logMean], by norm_num [trainArea, requiredArea,
      logMean], ?_⟩
  refine ⟨⟨train (1 / 4) (by norm_num) (by norm_num), ?_⟩, by norm_num, half_approach_area_bound,
    ?_⟩
  · norm_num [installedTrainArea, train, trainMatch, unitStream, requiredArea, logMean]
  intro d e hd hde _
  have he := hd.trans hde
  have identity : (trainArea e - trainArea d) * (d * e) = (e - d) * (100 * d * e - 1) := by
    simp [trainArea, requiredArea, logMean]
    field_simp
    ring
  calc
    trainArea e ≤ trainArea d ↔ trainArea e - trainArea d ≤ 0 := sub_nonpos.symm
    _ ↔ (trainArea e - trainArea d) * (d * e) ≤ 0 := by
      rw [← mul_le_mul_iff_left₀ (mul_pos hd he), zero_mul]
    _ ↔ (e - d) * (100 * d * e - 1) ≤ 0 := by rw [identity]
    _ ↔ 100 * d * e - 1 ≤ 0 := by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ (b := 100 * d * e - 1) (c :=
        0) (sub_pos.mpr hde))
    _ ↔ _ := sub_nonpos

private theorem covered_ends (ss : List Stream) (a b : ℝ)
    (h : ∀ s ∈ ss, a ≤ s.low ∧ s.low + s.span ≤ b) :
    inventory ss a = total ss ∧ inventory ss b = 0 := by
  induction ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
    obtain ⟨hs, ht⟩ := h s List.mem_cons_self
    obtain ⟨ha, hb⟩ := ih (fun x hx => h x (List.mem_cons_of_mem s hx))
    exact ⟨congrArg₂ (· + ·) (above_below_low s hs) ha,
      by change s.above b + inventory ss b = 0; rw [above_past_high s ht, hb, add_zero]⟩

open Chemlib.Foundations Chemlib.Foundations.Premises
open Chemlib.ChemicalEngineering.HeatExchangerLMTD

/-- A feasible network subject to an explicit process matching policy. -/
structure PinchNetworkAssumptions where
  /-- Heat recovery problem. -/
  problem : Problem
  /-- Minimum temperature approach. -/
  d : ℝ
  approach : 0 < d
  /-- Proposed exchanger network. -/
  network : Network problem d
  /-- Admissible matches. -/
  allowed : Stream → Stream → Prop
  permitted : ∀ m ∈ network.exchangers, allowed m.hot m.cold
  active : ∀ m ∈ network.exchangers, 0 < m.hot.duty
  kelvin : ∀ m ∈ network.exchangers, 0 < m.cold.low
  /-- Overall heat transfer coefficient. -/
  U : ℝ
  coefficient : 0 < U

/-- A train accepting only contacts whose cold inlet is at least four kelvins. -/
theorem pinchNetwork_nonempty : Nonempty PinchNetworkAssumptions := by
  refine ⟨⟨balancedPair, 1 / 2, by norm_num, train _ (by norm_num) (by norm_num),
    fun _ c => 4 ≤ c.low, ?_, ?_, ?_, 1, zero_lt_one⟩⟩ <;>
    norm_num [train, trainMatch, unitStream]

variable (s : PinchNetworkAssumptions)

/-- Heat flux per unit area at a given driving temperature. -/
instance : LinearTransportLaw PinchNetworkAssumptions where
  L n := n.U
  J n x := n.U * x
  nonneg n := n.coefficient.le
  linear _ _ := rfl

/-- Required countercurrent area computed from actual terminal differences. -/
def matchArea (m : Match s.d) :=
  requiredArea m.hot.duty s.U
    (m.hot.low + m.hot.span - (m.cold.low + m.cold.span)) (m.hot.low - m.cold.low)

/-- Each installed match has positive area and transfers its duty at the logarithmic mean. -/
theorem matchArea_balance (m : Match s.d) (hm : m ∈ s.network.exchangers) :
    let x := m.hot.low + m.hot.span - (m.cold.low + m.cold.span)
    let y := m.hot.low - m.cold.low
    0 < matchArea s m ∧
      matchArea s m * LinearTransportLaw.J s (logMean x y) = m.hot.duty := by
  have hl : m.cold.low < m.hot.low := by linarith [m.low_approach, s.approach]
  have hh : m.cold.low + m.cold.span < m.hot.low + m.hot.span := by
    linarith [m.high_approach, s.approach]
  have hc := s.kelvin m hm
  have ht := hc.trans hl
  intro x y
  constructor
  · exact requiredArea_pos_of_temperatures
      ⟨_, add_pos ht m.hot.span_pos⟩ ⟨_, ht⟩ ⟨_, hc⟩ ⟨_, add_pos hc m.cold.span_pos⟩
      (s.active m hm) s.coefficient hh hl
  · have hmean : 0 < logMean x y := by
      by_cases he : x = y
      · rw [he, logMean_self]
        exact sub_pos.mpr hl
      exact logMean_pos (sub_pos.mpr hh) (sub_pos.mpr hl) he
    change matchArea s m * (s.U * logMean x y) = _
    rw [← mul_assoc]
    exact requiredArea_factors s.coefficient.ne' hmean.ne'

/-- With no permissible process contacts each utility must supply the entire opposite load. -/
theorem forbidden_matches_utilities (h : ∀ a b, ¬s.allowed a b) :
    total s.network.heated = total s.problem.cold ∧
      total s.network.cooled = total s.problem.hot := by
  have he : s.network.exchangers = [] := List.eq_nil_iff_forall_not_mem.mpr
    fun m hm => h _ _ (s.permitted m hm)
  have hh := s.network.hot_total
  have hc := s.network.cold_total
  rw [he] at hh hc
  simpa [total] using And.intro hc.symm hh.symm

/-- No process contact on the balanced example forces excess heating over the cascade target. -/
theorem matching_gap (hp : s.problem = balancedPair) (hd : s.d < 1)
    (h : ∀ a b, ¬s.allowed a b) :
    hotTarget s.problem s.d < total s.network.heated := by
  rw [(forbidden_matches_utilities s h).1, hp, (balanced_pair_targets s.approach hd).1]
  simpa [balancedPair, total, unitStream] using hd

/-- A utility-only network realizes the strict gap with all process matches forbidden. -/
theorem matching_gap_example :
    ∃ n : PinchNetworkAssumptions, (∀ a b, ¬n.allowed a b) ∧
      hotTarget n.problem n.d < total n.network.heated := by
  let net : Network balancedPair (1 / 2) :=
    ⟨[], balancedPair.cold, balancedPair.hot, by simp [inventory], by simp [inventory],
      by simp [total], by simp [total]⟩
  let n : PinchNetworkAssumptions :=
    ⟨balancedPair, 1 / 2, by norm_num, net, fun _ _ => False, by simp [net],
      by simp [net], by simp [net], 1, zero_lt_one⟩
  exact ⟨n, fun _ _ => id, matching_gap n rfl (by norm_num [n]) (fun _ _ => id)⟩

end
end FormalChem.ChemicalEngineering.PinchAnalysis
