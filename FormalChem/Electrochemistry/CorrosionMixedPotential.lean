import Chemlib.Electrochemistry.TafelKinetics

/-!
# Mixed potential of two Tafel reactions

The two reactions share one surface potential, with no ohmic drop. The slopes
are positive potential increments per natural-log unit (multiply by log 10 for
volts per decade). Currents use a common density unit. The cathodic branch is
given as a magnitude and enters the net current with a minus sign.

## ModelAssumptions

- **Dimensions and positivity**: Anodic and cathodic exchange current densities `ia` and `ic` (common current-density units, e.g., `A·m⁻²`, `ia_pos : 0 < ia`, `ic_pos : 0 < ic`), natural-logarithm Tafel slopes `a` and `b` (`V`, multiply by `Real.log 10` for `V·dec⁻¹`, `a_pos : 0 < a`, `b_pos : 0 < b`), and equilibrium potentials `ea` and `ec` (`V`, unconstrained in sign or ordering).
- **Model choices**: Couples one irreversible anodic Tafel branch and one irreversible cathodic Tafel branch (`partialCurrent`, `netCurrent`) on a single uniform equipotential surface at zero net external current (`netCurrent = 0`). Reverse Butler–Volmer branches near `ea` or `ec`, solution ohmic drop, mass-transport limiting currents, passive films, and additional redox couples are excluded.
- **Validity window**: Existence, uniqueness, and closed-form mixed-potential/corrosion-current formulas (`mixedPotential_existsUnique`, `mixedPotential_iff`, `mixedPotential_inverse_slope_formula`, `corrosionCurrent_formula`, `modelAssumptions_bridge`) hold for all `ia, ic, a, b > 0` and all real `ea, ec`, even when `E` falls outside `[ea, ec]` (`mixedPotential_outside_example`). Physically, dropping reverse Butler–Volmer terms requires large dimensionless drives `(E - ea) / a` and `(ec - E) / b`; `ea ≤ E ≤ ec` holds if and only if `-(ec - ea) / b ≤ Real.log (ic / ia) ≤ (ec - ea) / a` (`mixedPotential_between_iff`), with strict containment guaranteed when `ic = ia` and `ea < ec` (`equal_exchange_strictly_between`, and weighted-mean equality characterized by `mixedPotential_weightedMean_iff`).
- **Failure modes**: Violating `ia_pos` or `ic_pos` (`ia ≤ 0` or `ic ≤ 0`) removes the hypotheses of `mixedPotential_iff`, `mixedPotential_existsUnique`, `corrosionCurrent_formula`, and `modelAssumptions_bridge` (and causes Lean's totalized `Real.log (ic / ia)` to evaluate on nonpositive ratios rather than tracking a genuine current balance); violating `a_pos` or `b_pos` (`a = 0` or `b = 0`) triggers Lean's `d / 0 = 0` in `partialCurrent`, removing the corresponding branch's exponential sensitivity and the hypotheses of `mixedPotential_iff` and `mixedPotential_existsUnique` (setting both slopes to `0` makes `netCurrent` independent of `E`, whereas a single zero Tafel slope can still yield a unique mixed potential, e.g., `ia = ic = b = 1`, `a = ea = ec = 0` gives `1 - exp (-E) = 0` uniquely at `E = 0`). Furthermore, raising the anodic Tafel slope `a` strictly reduces `dissolutionCurrent` if and only if `0 < (ec - ea) + b * Real.log (ic / ia)` (`corrosionCurrent_decreases_slope_iff`), and can increase it when `(ec - ea) + b * Real.log (ic / ia) < 0` (`corrosionCurrent_slope_reversal`). Outside `ModelAssumptions`, `netCurrent_zero_iff` holds unconditionally for all real parameters, `partialCurrent_pos` requires only `0 < ia`, `corrosionCurrent_eq_common` requires `0 < ia` and `netCurrent ia ic a b ea ec E = 0`, `partialCurrent_log_ratio` requires only `0 < ia` and `0 < r`, and the concrete counterexamples `mixedPotential_outside_example` and `corrosionCurrent_slope_reversal` are unconditional.
- **Prerequisite structure**: `ModelAssumptions` (10 local fields; no parent).
-/

namespace FormalChem.Electrochemistry.CorrosionMixedPotential

noncomputable section

/-- Positive Tafel branch at a signed driving potential. -/
def partialCurrent (exchange slope drive : ℝ) : ℝ :=
  Chemlib.Electrochemistry.bvForward exchange 1 slope⁻¹ drive

/-- Signed sum of the two partial current densities. -/
def netCurrent (ia ic a b ea ec E : ℝ) : ℝ :=
  partialCurrent ia a (E - ea) - partialCurrent ic b (ec - E)

/-- Anodic dissolution current density evaluated at a given surface potential. -/
def dissolutionCurrent (ia a ea E : ℝ) : ℝ := partialCurrent ia a (E - ea)

variable {ia ic a b ea ec E : ℝ}

private theorem branch (i s d : ℝ) : partialCurrent i s d = i * Real.exp (d / s) := by
  simp [partialCurrent, Chemlib.Electrochemistry.bvForward, div_eq_mul_inv, mul_comm]

theorem partialCurrent_pos (hi : 0 < ia) : 0 < partialCurrent ia a E :=
  Chemlib.Electrochemistry.bvForward_pos hi _ _ _

theorem partialCurrent_log_ratio (hi : 0 < ia) {r : ℝ} (hr : 0 < r) :
    Chemlib.Electrochemistry.TafelKinetics.tafelLog (partialCurrent ia a E) r = Real.log (ia / r) + E / a := by
  simpa [partialCurrent, div_eq_mul_inv, mul_comm] using
    (Chemlib.Electrochemistry.TafelKinetics.tafelLog_eq_affine (alpha := 1) (f := a⁻¹) (eta := E) hi hr)

theorem netCurrent_zero_iff :
    netCurrent ia ic a b ea ec E = 0 ↔
      partialCurrent ia a (E - ea) = partialCurrent ic b (ec - E) := sub_eq_zero

theorem corrosionCurrent_eq_common (hi : 0 < ia) (h : netCurrent ia ic a b ea ec E = 0) :
    0 < dissolutionCurrent ia a ea E ∧
    dissolutionCurrent ia a ea E = |partialCurrent ia a (E - ea)| ∧
    dissolutionCurrent ia a ea E = |-(partialCurrent ic b (ec - E))| := by
  rw [abs_neg, ← netCurrent_zero_iff.mp h, abs_of_pos (partialCurrent_pos hi)]
  exact ⟨partialCurrent_pos hi, rfl, rfl⟩

private theorem balance (hi : 0 < ia) (hj : 0 < ic) :
    netCurrent ia ic a b ea ec E = 0 ↔
      (E - ea) / a = Real.log (ic / ia) + (ec - E) / b := by
  rw [netCurrent_zero_iff, branch, branch, ← Real.exp_log hi, ← Real.exp_log hj]
  simp only [← Real.exp_add, Real.exp_injective.eq_iff, ← Real.exp_sub, Real.log_exp]
  constructor <;> intro h <;> linarith

theorem mixedPotential_iff (hi : 0 < ia) (hj : 0 < ic) (ha : 0 < a) (hb : 0 < b) :
    netCurrent ia ic a b ea ec E = 0 ↔
      E = ea + a * ((ec - ea) + b * Real.log (ic / ia)) / (a + b) := by
  rw [balance hi hj]
  have hs := (add_pos ha hb).ne'
  constructor <;> intro h <;> field_simp [ha.ne', hb.ne', hs] at h ⊢ <;> linarith only [h]

theorem mixedPotential_existsUnique (hi : 0 < ia) (hj : 0 < ic) (ha : 0 < a) (hb : 0 < b) :
    ∃! E, netCurrent ia ic a b ea ec E = 0 :=
  ⟨_, (mixedPotential_iff hi hj ha hb).2 rfl, fun _ => (mixedPotential_iff hi hj ha hb).1⟩

theorem mixedPotential_inverse_slope_formula (hi : 0 < ia) (hj : 0 < ic)
    (ha : 0 < a) (hb : 0 < b) (h : netCurrent ia ic a b ea ec E = 0) :
    E = (ea / a + ec / b + Real.log (ic / ia)) / (1 / a + 1 / b) := by
  apply (eq_div_iff (by positivity)).2
  have H := (balance hi hj).1 h
  field_simp [ha.ne', hb.ne'] at H ⊢
  linarith only [H]

theorem mixedPotential_weightedMean_iff (hi : 0 < ia) (hj : 0 < ic)
    (ha : 0 < a) (hb : 0 < b) (h : netCurrent ia ic a b ea ec E = 0) :
    E = (ea / a + ec / b) / (1 / a + 1 / b) ↔ ic = ia := by
  rw [mixedPotential_inverse_slope_formula hi hj ha hb h]
  have hs : 0 < 1 / a + 1 / b := by positivity
  rw [div_left_inj₀ hs.ne', add_eq_left, Real.log_div hj.ne' hi.ne', sub_eq_zero]
  exact ⟨Real.log_injOn_pos hj hi, congrArg Real.log⟩

theorem mixedPotential_between_iff (hi : 0 < ia) (hj : 0 < ic)
    (ha : 0 < a) (hb : 0 < b) (h : netCurrent ia ic a b ea ec E = 0) :
    (ea ≤ E ∧ E ≤ ec) ↔
      (-(ec - ea) / b ≤ Real.log (ic / ia) ∧ Real.log (ic / ia) ≤ (ec - ea) / a) := by
  rw [(mixedPotential_iff hi hj ha hb).1 h, div_le_iff₀ hb, le_div_iff₀ ha]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · apply le_of_mul_le_mul_left (a := a) _ ha
      have hh := (le_div_iff₀ (add_pos ha hb)).1 (nonneg_of_le_add_right hl)
      linarith only [hh]
    · apply le_of_mul_le_mul_left (a := b) _ hb
      have hh := (div_le_iff₀ (add_pos ha hb)).1 ((le_sub_iff_add_le').2 hu)
      linarith only [hh]
  · rintro ⟨hl, hu⟩
    constructor
    · apply le_add_of_nonneg_right
      exact div_nonneg (mul_nonneg ha.le (by linarith only [hl])) (add_pos ha hb).le
    · have hh := mul_le_mul_of_nonneg_left hu hb.le
      have hd : a * ((ec - ea) + b * Real.log (ic / ia)) / (a + b) ≤ ec - ea :=
        (div_le_iff₀ (add_pos ha hb)).2 (by linarith only [hh])
      linarith only [hd]

theorem equal_exchange_strictly_between (hi : 0 < ia) (ha : 0 < a) (hb : 0 < b)
    (he : ea < ec) (h : netCurrent ia ia a b ea ec E = 0) : ea < E ∧ E < ec := by
  rw [(mixedPotential_iff hi hi ha hb).1 h]
  simp only [div_self hi.ne', Real.log_one, mul_zero, add_zero]
  constructor
  · exact lt_add_of_pos_right _ (div_pos (mul_pos ha (sub_pos.mpr he)) (add_pos ha hb))
  · have hh : a * (ec - ea) / (a + b) < ec - ea :=
      (div_lt_iff₀ (add_pos ha hb)).2 (by nlinarith only [mul_pos hb (sub_pos.mpr he)])
    linarith

theorem mixedPotential_outside_example :
    netCurrent 1 (Real.exp 3) 1 1 0 1 2 = 0 ∧ (1 : ℝ) < 2 := by
  rw [mixedPotential_iff (by norm_num) (Real.exp_pos _) (by norm_num) (by norm_num)]
  norm_num

theorem corrosionCurrent_formula (hi : 0 < ia) (hj : 0 < ic) (ha : 0 < a) (hb : 0 < b)
    (h : netCurrent ia ic a b ea ec E = 0) :
    dissolutionCurrent ia a ea E =
      ia * Real.exp (((ec - ea) + b * Real.log (ic / ia)) / (a + b)) := by
  rw [dissolutionCurrent, branch, (mixedPotential_iff hi hj ha hb).1 h, add_sub_cancel_left]
  congr 2
  field_simp

theorem corrosionCurrent_increases_exchange {ic' E' : ℝ} (hi : 0 < ia) (hj : 0 < ic)
    (ha : 0 < a) (hb : 0 < b) (hlt : ic < ic')
    (h : netCurrent ia ic a b ea ec E = 0) (h' : netCurrent ia ic' a b ea ec E' = 0) :
    dissolutionCurrent ia a ea E < dissolutionCurrent ia a ea E' := by
  rw [corrosionCurrent_formula hi hj ha hb h, corrosionCurrent_formula hi (hj.trans hlt) ha hb h']
  gcongr

theorem corrosionCurrent_decreases_slope_iff {a' E' : ℝ} (hi : 0 < ia) (hj : 0 < ic)
    (ha : 0 < a) (hb : 0 < b) (hlt : a < a')
    (h : netCurrent ia ic a b ea ec E = 0) (h' : netCurrent ia ic a' b ea ec E' = 0) :
    dissolutionCurrent ia a' ea E' < dissolutionCurrent ia a ea E ↔
      0 < (ec - ea) + b * Real.log (ic / ia) := by
  rw [corrosionCurrent_formula hi hj (ha.trans hlt) hb h', corrosionCurrent_formula hi hj ha hb h,
    mul_lt_mul_iff_right₀ hi, Real.exp_lt_exp, div_lt_div_iff₀ (add_pos (ha.trans hlt) hb)
      (add_pos ha hb)]
  constructor
  · intro hcmp
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonpos_left (show a + b ≤ a' + b by linarith) hn)) hcmp
  · intro hn
    exact mul_lt_mul_of_pos_left (show a + b < a' + b by linarith) hn

theorem corrosionCurrent_slope_reversal :
    ∃ E E' : ℝ, netCurrent 1 (Real.exp (-2)) 1 1 0 1 E = 0 ∧
      netCurrent 1 (Real.exp (-2)) 2 1 0 1 E' = 0 ∧
      dissolutionCurrent 1 1 0 E < dissolutionCurrent 1 2 0 E' := by
  have hj := Real.exp_pos (-2)
  obtain ⟨E, h, _⟩ := mixedPotential_existsUnique (ea := 0) (ec := 1)
    zero_lt_one hj zero_lt_one zero_lt_one
  obtain ⟨E', h', _⟩ := mixedPotential_existsUnique (ea := 0) (ec := 1)
    zero_lt_one hj (show (0 : ℝ) < 2 by norm_num) zero_lt_one
  refine ⟨E, E', h, h', ?_⟩
  rw [corrosionCurrent_formula zero_lt_one hj zero_lt_one zero_lt_one h,
    corrosionCurrent_formula zero_lt_one hj (by norm_num) zero_lt_one h']
  simp only [div_one, Real.log_exp, one_mul, Real.exp_lt_exp]
  norm_num

section ButlerVolmer

open Filter Chemlib.Electrochemistry.TafelKinetics

/-- Both redox couples contribute their signed forward and reverse currents
at the same surface potential. -/
def fullNetCurrent (ia αa fa Ea ic αc fc Ec E : ℝ) : ℝ :=
  netAnodicCurrent ia αa fa (E - Ea) + netAnodicCurrent ic αc fc (E - Ec)

variable {αa fa Ea αc fc Ec : ℝ}

private theorem couple_strictMono {i α f : ℝ} (hi : 0 < i) (hf : 0 < f)
    (hα : 0 < α) (hα' : α < 1) : StrictMono (netAnodicCurrent i α f) := by
  intro x y hxy
  exact sub_lt_sub (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (mul_pos hα hf))) hi)
    (reverse_branch_strictAnti_overpotential hi hα' hf hxy)

theorem fullNetCurrent_strictMono (hia : 0 < ia) (hic : 0 < ic) (hfa : 0 < fa) (hfc : 0 < fc)
    (hαa : 0 < αa) (hαa' : αa < 1) (hαc : 0 < αc) (hαc' : αc < 1) :
    StrictMono (fullNetCurrent ia αa fa Ea ic αc fc Ec) := by
  intro x y hxy
  exact add_lt_add (couple_strictMono hia hfa hαa hαa' (sub_lt_sub_right hxy Ea))
    (couple_strictMono hic hfc hαc hαc' (sub_lt_sub_right hxy Ec))

private theorem couple_atTop {i α f : ℝ} (e : ℝ) (hi : 0 < i) (hf : 0 < f)
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun x => netAnodicCurrent i α f (x - e)) atTop atTop := by
  have hd : Tendsto (fun x : ℝ => x - e) atTop atTop :=
    tendsto_atTop_add_const_right _ (-e) tendsto_id
  have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hα')) hf
  have hp := (Real.tendsto_exp_atTop.comp (hd.const_mul_atTop (mul_pos hα hf))).const_mul_atTop hi
  have hr := (Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg hn)).const_mul i
  exact hp.atTop_add hr.neg

private theorem couple_atBot {i α f : ℝ} (e : ℝ) (hi : 0 < i) (hf : 0 < f)
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun x => netAnodicCurrent i α f (x - e)) atBot atBot := by
  have hd : Tendsto (fun x : ℝ => x - e) atBot atBot :=
    tendsto_atBot_add_const_right _ (-e) tendsto_id
  have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hα')) hf
  have hp := (Real.tendsto_exp_atBot.comp (hd.const_mul_atBot (mul_pos hα hf))).const_mul i
  have hr := (Real.tendsto_exp_atTop.comp (hd.const_mul_atBot_of_neg hn)).const_mul_atTop hi
  exact hp.add_atBot (tendsto_neg_atTop_atBot.comp hr)

/-- Continuity and the two infinite limits give a zero for any ordering of
the equilibrium potentials. Strict monotonicity makes it unique. -/
theorem fullNetCurrent_existsUnique_zero (hia : 0 < ia) (hic : 0 < ic)
    (hfa : 0 < fa) (hfc : 0 < fc) (hαa : 0 < αa) (hαa' : αa < 1)
    (hαc : 0 < αc) (hαc' : αc < 1) :
    ∃! E, fullNetCurrent ia αa fa Ea ic αc fc Ec E = 0 := by
  have hc : Continuous (fullNetCurrent ia αa fa Ea ic αc fc Ec) := by
    unfold fullNetCurrent netAnodicCurrent Chemlib.Electrochemistry.bvForward
      Chemlib.Electrochemistry.bvReverse
    fun_prop
  have ht := (couple_atTop Ea hia hfa hαa hαa').atTop_add_atTop (couple_atTop Ec hic hfc hαc hαc')
  have hb := (couple_atBot Ea hia hfa hαa hαa').atBot_add_atBot (couple_atBot Ec hic hfc hαc hαc')
  obtain ⟨E, hE⟩ := hc.surjective ht hb 0
  refine ⟨E, hE, fun x hx => ?_⟩
  exact (fullNetCurrent_strictMono (Ea := Ea) (Ec := Ec) hia hic hfa hfc hαa hαa' hαc hαc').injective
    (hx.trans hE.symm)

private theorem couple_zero (i α f : ℝ) : netAnodicCurrent i α f 0 = 0 :=
  sub_eq_zero.mpr branches_intersect_at_zero

theorem fullMixedPotential_between (hia : 0 < ia) (hic : 0 < ic) (hfa : 0 < fa) (hfc : 0 < fc)
    (hαa : 0 < αa) (hαa' : αa < 1) (hαc : 0 < αc) (hαc' : αc < 1)
    (he : Ea < Ec) (hE : fullNetCurrent ia αa fa Ea ic αc fc Ec E = 0) :
    Ea < E ∧ E < Ec := by
  have hm := fullNetCurrent_strictMono (Ea := Ea) (Ec := Ec) hia hic hfa hfc hαa hαa' hαc hαc'
  constructor
  · apply hm.lt_iff_lt.mp
    rw [hE, fullNetCurrent, sub_self, couple_zero, zero_add, ← couple_zero ic αc fc]
    exact couple_strictMono hic hfc hαc hαc' (sub_neg.mpr he)
  · apply hm.lt_iff_lt.mp
    rw [hE, fullNetCurrent, sub_self, couple_zero, add_zero]
    exact netAnodicCurrent_pos hia hfa (sub_pos.mpr he)

/-- With the matching natural-log slopes, the Tafel approximation omits exactly
the cathodic couple's forward branch and the anodic couple's reverse branch.
Their magnitudes bound the absolute error at every potential. -/
theorem fullNetCurrent_sub_tafel_bound (hia : 0 ≤ ia) (hic : 0 ≤ ic)
    (ha : a = (αa * fa)⁻¹) (hb : b = ((1 - αc) * fc)⁻¹) :
    fullNetCurrent ia αa fa Ea ic αc fc Ec E - netCurrent ia ic a b Ea Ec E =
        ic * Real.exp (αc * fc * (E - Ec)) - ia * Real.exp (-(1 - αa) * fa * (E - Ea)) ∧
    |fullNetCurrent ia αa fa Ea ic αc fc Ec E - netCurrent ia ic a b Ea Ec E| ≤
        ic * Real.exp (αc * fc * (E - Ec)) + ia * Real.exp (-(1 - αa) * fa * (E - Ea)) := by
  have he : fullNetCurrent ia αa fa Ea ic αc fc Ec E - netCurrent ia ic a b Ea Ec E =
      ic * Real.exp (αc * fc * (E - Ec)) - ia * Real.exp (-(1 - αa) * fa * (E - Ea)) := by
    simp only [ha, hb, fullNetCurrent, netAnodicCurrent, netCurrent, partialCurrent,
      Chemlib.Electrochemistry.bvForward, Chemlib.Electrochemistry.bvReverse, inv_inv, one_mul]
    rw [show (1 - αc) * fc * (Ec - E) = -(1 - αc) * fc * (E - Ec) by ring]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact (abs_sub _ _).trans_eq (congrArg₂ (· + ·)
    (abs_of_nonneg (mul_nonneg hic (Real.exp_pos _).le))
    (abs_of_nonneg (mul_nonneg hia (Real.exp_pos _).le)))

end ButlerVolmer

/-- Parameters of two independent reactions on a single equipotential surface. -/
structure ModelAssumptions where
  ia : ℝ
  ic : ℝ
  a : ℝ
  b : ℝ
  ea : ℝ
  ec : ℝ
  ia_pos : 0 < ia
  ic_pos : 0 < ic
  a_pos : 0 < a
  b_pos : 0 < b

private theorem model_inhabited : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, 0, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    ∃! E, netCurrent m.ia m.ic m.a m.b m.ea m.ec E = 0 ∧
      0 < dissolutionCurrent m.ia m.a m.ea E := by
  obtain ⟨E, h, hu⟩ := mixedPotential_existsUnique (ea := m.ea) (ec := m.ec)
    m.ia_pos m.ic_pos m.a_pos m.b_pos
  exact ⟨E, ⟨h, partialCurrent_pos m.ia_pos⟩, fun x hx => hu x hx.1⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  model_inhabited

end FormalChem.Electrochemistry.CorrosionMixedPotential
