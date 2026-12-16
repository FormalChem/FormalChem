import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute hardness and charge transfer

The Parr-Pearson quadratic is local in the electron-number increment at fixed
nuclei. Unit steps define the ionization energy and electron affinity in this
model. Positive transfer adds electrons to the first partner. Hardness is
half the curvature in this convention (Parr and Pearson, JACS 105, 7512-7516).

Comparisons between configurations need more information than the curvature
of one quadratic. We give a sufficient constraint for maximum hardness and
an exchange criterion with an explicit residual free-energy contribution.
-/

namespace FormalChem.OrganicAndInorganic.HSABHardness

noncomputable section

structure Species where
  reference : ℝ
  mu : ℝ
  eta : ℝ

def energy (s : Species) (n : ℝ) : ℝ := s.reference + s.mu * n + s.eta * n ^ 2

def chi (s : Species) : ℝ := -s.mu

def ionization (s : Species) : ℝ := energy s (-1) - energy s 0

def affinity (s : Species) : ℝ := energy s 0 - energy s 1

private theorem energy_slope (s : Species) (n : ℝ) :
    HasDerivAt (energy s) (s.mu + 2 * s.eta * n) n := by
  have h := ((hasDerivAt_const n s.reference).add
    ((hasDerivAt_id n).const_mul s.mu)).add (((hasDerivAt_id n).pow 2).const_mul s.eta)
  change HasDerivAt (energy s) _ n at h
  convert h using 1
  simp
  ring

theorem energy_derivatives (s : Species) (n : ℝ) :
    deriv (energy s) n = -chi s + 2 * s.eta * n ∧
      deriv (deriv (energy s)) n = 2 * s.eta := by
  have h : deriv (energy s) = fun x => s.mu + 2 * s.eta * x :=
    funext fun x => (energy_slope s x).deriv
  rw [h]
  constructor
  · simp [chi]
  · simp

theorem mulliken_electronegativity (s : Species) :
    chi s = (ionization s + affinity s) / 2 := by
  unfold chi ionization affinity energy
  ring

theorem pearson_hardness (s : Species) :
    s.eta = (ionization s - affinity s) / 2 := by
  unfold ionization affinity energy
  ring

def transferEnergy (a b : Species) (q : ℝ) : ℝ :=
  (energy a q - energy a 0) + (energy b (-q) - energy b 0)

def optimalTransfer (a b : Species) : ℝ :=
  (chi a - chi b) / (2 * (a.eta + b.eta))

theorem transfer_energy_expansion (a b : Species) (q : ℝ) :
    transferEnergy a b q = (a.eta + b.eta) * q ^ 2 - (chi a - chi b) * q := by
  unfold transferEnergy energy chi
  ring

theorem transfer_complete_square (a b : Species) (h : 0 < a.eta + b.eta) (q : ℝ) :
    transferEnergy a b q = (a.eta + b.eta) * (q - optimalTransfer a b) ^ 2 -
      (chi a - chi b) ^ 2 / (4 * (a.eta + b.eta)) := by
  rw [transfer_energy_expansion]
  unfold optimalTransfer
  field_simp [h.ne']
  ring

theorem unique_optimal_transfer (a b : Species) (h : 0 < a.eta + b.eta) (q : ℝ) :
    (∀ r, transferEnergy a b q ≤ transferEnergy a b r) ↔ q = optimalTransfer a b := by
  constructor
  · intro hmin
    have hh := hmin (optimalTransfer a b)
    rw [transfer_complete_square a b h q, transfer_complete_square a b h (optimalTransfer a b),
      sub_self, zero_pow (by decide), mul_zero, sub_le_sub_iff_right] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  · rintro rfl r
    rw [transfer_complete_square a b h (optimalTransfer a b), transfer_complete_square a b h r,
      sub_self, zero_pow (by decide), mul_zero, sub_le_sub_iff_right]
    exact mul_nonneg h.le (sq_nonneg _)

section LocalEnergy

open Filter
open scoped Topology Asymptotics

variable {E : ℝ → ℝ} {N₀ μ η : ℝ}

/-- The species energy is the quadratic Taylor polynomial in electron-number increment. -/
theorem quadratic_taylor_remainder (hE : ContDiffAt ℝ 2 E N₀)
    (hμ : deriv E N₀ = μ) (hη : iteratedDeriv 2 E N₀ = 2 * η) :
    (fun h => E (N₀ + h) - energy ⟨E N₀, μ, η⟩ h) =o[𝓝 0] fun h => h ^ 2 := by
  obtain ⟨s, hs, hEs⟩ := hE.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hN := Metric.mem_ball_self (x := N₀) hr
  have ht := taylor_isLittleO (n := 2) (convex_ball N₀ r) hN (hEs.mono hrs)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds N₀ hr)] at ht
  have hshift : Tendsto (fun h : ℝ => N₀ + h) (𝓝 0) (𝓝 N₀) := by
    simpa using (tendsto_const_nhds (x := N₀)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  refine (ht.comp_tendsto hshift).congr (fun h => ?_) (fun h => by simp)
  simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball hN, hη,
    smul_eq_mul, energy]
  norm_num [hμ]
  ring

private theorem quadratic_taylor_remainder_neg (hE : ContDiffAt ℝ 2 E N₀)
    (hμ : deriv E N₀ = μ) (hη : iteratedDeriv 2 E N₀ = 2 * η) :
    (fun h => E (N₀ - h) - energy ⟨E N₀, μ, η⟩ (-h)) =o[𝓝 0] fun h => h ^ 2 := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  simpa only [Function.comp_def, sub_eq_add_neg, neg_sq] using
    (quadratic_taylor_remainder hE hμ hη).comp_tendsto hn

/-- The centered difference tends to the electronegativity. For a quadratic,
the unit step already gives Mulliken's `(I + A) / 2`. -/
theorem finiteDiff_electronegativity_tendsto (hE : ContDiffAt ℝ 2 E N₀)
    (hμ : deriv E N₀ = μ) :
    Tendsto (fun h => (E (N₀ - h) - E (N₀ + h)) / (2 * h)) (𝓝[≠] 0) (𝓝 (-μ)) := by
  have hd : HasDerivAt E μ N₀ := hμ ▸ (hE.differentiableAt (by norm_num)).hasDerivAt
  have hm : HasDerivAt (fun h => E (N₀ - h)) (μ * -1) 0 :=
    (show HasDerivAt E μ (N₀ - 0) by simpa using hd).comp 0 ((hasDerivAt_id' 0).const_sub N₀)
  have hp : HasDerivAt (fun h => E (N₀ + h)) (μ * 1) 0 :=
    (show HasDerivAt E μ (N₀ + 0) by simpa using hd).comp 0 ((hasDerivAt_id' 0).const_add N₀)
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp ((hm.sub hp).div_const 2)
  rw [show (μ * -1 - μ * 1) / 2 = -μ by ring] at ht
  refine ht.congr' (Eventually.of_forall fun h => ?_)
  simp only [smul_eq_mul, Pi.sub_apply, zero_add, sub_zero, add_zero, sub_self, zero_div]
  ring

/-- The symmetric second difference measures half the curvature, the
Parr–Pearson convention for absolute hardness. -/
theorem finiteDiff_hardness_tendsto (hE : ContDiffAt ℝ 2 E N₀)
    (hη : iteratedDeriv 2 E N₀ = 2 * η) :
    Tendsto (fun h => (E (N₀ + h) - 2 * E N₀ + E (N₀ - h)) / (2 * h ^ 2))
      (𝓝[≠] 0) (𝓝 η) := by
  have hr := (quadratic_taylor_remainder hE rfl hη).add
    (quadratic_taylor_remainder_neg hE rfl hη)
  have ht := (hr.tendsto_div_nhds_zero.div_const 2).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [zero_div] at ht
  rw [← tendsto_sub_nhds_zero_iff]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  dsimp [energy]
  field_simp
  ring

/-- Opposite electron-number increments give the quadratic interaction minimized
in `unique_optimal_transfer` when the sum of the hardnesses is positive. -/
theorem variational_interaction_secondOrder {EA EB : ℝ → ℝ} {NA NB μA μB ηA ηB : ℝ}
    (hA : ContDiffAt ℝ 2 EA NA) (hμA : deriv EA NA = μA) (hηA : iteratedDeriv 2 EA NA = 2 * ηA)
    (hB : ContDiffAt ℝ 2 EB NB) (hμB : deriv EB NB = μB) (hηB : iteratedDeriv 2 EB NB = 2 * ηB) :
    (fun h => (EA (NA + h) - EA NA) + (EB (NB - h) - EB NB) -
      transferEnergy ⟨EA NA, μA, ηA⟩ ⟨EB NB, μB, ηB⟩ h) =o[𝓝 0] fun h => h ^ 2 := by
  have hr := (quadratic_taylor_remainder hA hμA hηA).add
    (quadratic_taylor_remainder_neg hB hμB hηB)
  refine hr.congr (fun h => ?_) (fun _ => rfl)
  dsimp [transferEnergy, energy]
  ring

end LocalEnergy

/-- The derivatives are the chemical potentials; their negatives are the electronegativities. -/
theorem sanderson_equalization (a b : Species) (h : 0 < a.eta + b.eta) (q : ℝ) :
    deriv (energy a) q = deriv (energy b) (-q) ↔ q = optimalTransfer a b := by
  rw [(energy_derivatives a q).1, (energy_derivatives b (-q)).1, optimalTransfer,
    eq_div_iff (mul_ne_zero (by norm_num) h.ne')]
  constructor <;> intro heq <;> linarith only [heq]

def stabilization (a b : Species) : ℝ := transferEnergy a b (optimalTransfer a b)

theorem stabilization_energy (a b : Species) (h : 0 < a.eta + b.eta) :
    stabilization a b = -((chi a - chi b) ^ 2) / (4 * (a.eta + b.eta)) ∧
    stabilization a b ≤ 0 ∧ (stabilization a b = 0 ↔ chi a = chi b) := by
  have he := transfer_complete_square a b h (optimalTransfer a b)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub, ← neg_div] at he
  change stabilization a b = _ at he
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · rw [he]
    simp [div_eq_zero_iff, h.ne', sub_eq_zero]

/-- Energy gained from a zero-chemical-potential electron reservoir. -/
theorem electrophilicity (s : Species) (h : 0 < s.eta) :
    let uptake := chi s / (2 * s.eta)
    energy s 0 - energy s uptake = (chi s) ^ 2 / (4 * s.eta) ∧
      ∀ n, energy s uptake ≤ energy s n := by
  let reservoir : Species := ⟨0, 0, 0⟩
  have hp : 0 < s.eta + reservoir.eta := by simpa [reservoir] using h
  have hq : optimalTransfer s reservoir = chi s / (2 * s.eta) := by
    simp [optimalTransfer, chi, reservoir]
  have hr (q : ℝ) : transferEnergy s reservoir q = energy s q - energy s 0 := by
    simp [transferEnergy, energy, reservoir]
  have hv := (stabilization_energy s reservoir hp).1
  rw [stabilization, hq, hr] at hv
  have hz : chi reservoir = 0 := by simp [chi, reservoir]
  rw [hz, sub_zero, show reservoir.eta = 0 from rfl, add_zero, neg_div] at hv
  constructor
  · linarith only [hv]
  · intro n
    have hm := (unique_optimal_transfer s reservoir hp _).2 rfl n
    rwa [hq, hr, hr, sub_le_sub_iff_right] at hm

/-- If the mean charged-state energy is fixed across configurations, the hardest
configuration has the lowest neutral energy. The charged-state constraint is explicit. -/
theorem maximum_hardness (s t : Species)
    (h : energy s (-1) + energy s 1 = energy t (-1) + energy t 1) :
    t.eta ≤ s.eta ↔ energy s 0 ≤ energy t 0 := by
  unfold energy at *
  constructor <;> intro ho <;> linarith

/-- At fixed nonzero gap the signed stabilization increases with total hardness. -/
theorem stabilization_order_at_fixed_gap (a b c d : Species)
    (hg : chi a - chi b = chi c - chi d) (hn : chi a ≠ chi b)
    (hp : 0 < a.eta + b.eta) (hlt : a.eta + b.eta < c.eta + d.eta) :
    stabilization a b < stabilization c d := by
  rw [(stabilization_energy a b hp).1, (stabilization_energy c d (hp.trans hlt)).1,
    ← hg, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    (by positivity) (by linarith)

/-- Matched minus crossed products for the exchange HB-SA + SB-HA -> HB-HA + SB-SA.
The residual is the change in all Gibbs free-energy terms outside charge transfer. -/
def exchangeFreeEnergy (ha sa hb sb : Species) (residual : ℝ) : ℝ :=
  stabilization ha hb + stabilization sa sb - stabilization ha sb - stabilization sa hb + residual

private def score (a b : Species) : ℝ := (chi a - chi b) ^ 2 / (a.eta + b.eta)

private theorem four_stabilization (a b : Species) (h : 0 < a.eta + b.eta) :
    4 * stabilization a b = -score a b := by
  rw [(stabilization_energy a b h).1, score]
  field_simp [h.ne']

theorem hsab_exchange_favorable_iff (ha sa hb sb : Species) (residual : ℝ)
    (hah : 0 < ha.eta) (has' : 0 < sa.eta) (hbh : 0 < hb.eta) (hbs : 0 < sb.eta) :
    exchangeFreeEnergy ha sa hb sb residual < 0 ↔
      (chi ha - chi sb) ^ 2 / (ha.eta + sb.eta) + (chi sa - chi hb) ^ 2 / (sa.eta + hb.eta) +
        4 * residual <
      (chi ha - chi hb) ^ 2 / (ha.eta + hb.eta) + (chi sa - chi sb) ^ 2 / (sa.eta + sb.eta) := by
  change _ ↔ score ha sb + score sa hb + 4 * residual < score ha hb + score sa sb
  unfold exchangeFreeEnergy
  constructor <;> intro he <;> linarith only [he,
    four_stabilization ha hb (add_pos hah hbh), four_stabilization sa sb (add_pos has' hbs),
    four_stabilization ha sb (add_pos hah hbs), four_stabilization sa hb (add_pos has' hbh)]

private theorem score_difference (a b c : Species) (hg : chi b = chi c)
    (hp : 0 < a.eta + b.eta) (hq : 0 < a.eta + c.eta) :
    score a c - score a b = ((chi a - chi b) ^ 2 * (b.eta - c.eta)) /
      ((a.eta + c.eta) * (a.eta + b.eta)) := by
  unfold score
  rw [← hg]
  field_simp [hp.ne', hq.ne']
  ring

/-- A common nonzero acid-base gap suffices for matching in the transfer-only exchange. -/
theorem hsab_matching_of_common_gap (ha sa hb sb : Species)
    (hsa : 0 < sa.eta) (hsb : 0 < sb.eta) (haOrd : sa.eta < ha.eta) (hbOrd : sb.eta < hb.eta)
    (hacid : chi ha = chi sa) (hbase : chi hb = chi sb) (hgap : chi sa ≠ chi hb) :
    exchangeFreeEnergy ha sa hb sb 0 < 0 := by
  apply (hsab_exchange_favorable_iff _ _ _ _ _ (hsa.trans haOrd) hsa (hsb.trans hbOrd) hsb).2
  change score ha sb + score sa hb + 4 * 0 < score ha hb + score sa sb
  have hd : (sa.eta + sb.eta) * (sa.eta + hb.eta) <
      (ha.eta + sb.eta) * (ha.eta + hb.eta) :=
    calc
      _ < (ha.eta + sb.eta) * (sa.eta + hb.eta) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hs : score ha sb - score ha hb < score sa sb - score sa hb := by
    rw [score_difference ha hb sb hbase (by linarith) (by linarith),
      score_difference sa hb sb hbase (by linarith) (by linarith), hacid]
    exact div_lt_div_of_pos_left (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hgap))
      (sub_pos.mpr hbOrd)) (mul_pos (add_pos hsa hsb) (add_pos hsa (hsb.trans hbOrd))) hd
  linarith

/-- Both acids accept from either base, yet the crossed pairs can be more stable. -/
theorem hsab_exchange_counterexample :
    ∃ ha sa hb sb : Species, 0 < sa.eta ∧ sa.eta < ha.eta ∧ 0 < sb.eta ∧ sb.eta < hb.eta ∧
      chi hb < chi sa ∧ chi sb < chi hb ∧ chi sa < chi ha ∧
      0 < exchangeFreeEnergy ha sa hb sb 0 := by
  refine ⟨⟨0, -5, 2⟩, ⟨0, -3, 1⟩, ⟨0, -2, 2⟩, ⟨0, -1, 1⟩, ?_⟩
  norm_num [exchangeFreeEnergy, stabilization, transferEnergy, optimalTransfer, energy, chi]

structure ModelAssumptions where
  acceptor : Species
  donor : Species
  acceptor_gap : affinity acceptor < ionization acceptor
  donor_gap : affinity donor < ionization donor

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  exact ⟨⟨⟨0, -5, 2⟩, ⟨0, -1, 1⟩, by norm_num [affinity, ionization, energy],
    by norm_num [affinity, ionization, energy]⟩⟩

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    let a := m.acceptor
    let b := m.donor
    (∀ q, transferEnergy a b (optimalTransfer a b) ≤ transferEnergy a b q) ∧
      deriv (energy a) (optimalTransfer a b) = deriv (energy b) (-optimalTransfer a b) ∧
      stabilization a b ≤ 0 := by
  have pos (s : Species) (hg : affinity s < ionization s) : 0 < s.eta := by
    rw [pearson_hardness]
    exact div_pos (sub_pos.mpr hg) (by norm_num)
  have hp := add_pos (pos _ m.acceptor_gap) (pos _ m.donor_gap)
  exact ⟨(unique_optimal_transfer _ _ hp _).2 rfl, (sanderson_equalization _ _ hp _).2 rfl,
    (stabilization_energy _ _ hp).2.1⟩

end

end FormalChem.OrganicAndInorganic.HSABHardness
