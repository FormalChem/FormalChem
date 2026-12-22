import Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir
import Chemlib.Kinetics.ArrheniusLaw

/-!
# Site blocking by an inert poison

The independent-site geometric ensemble law assumes `0 < clean` and `theta ∈ [0, 1]`.
Site conservation determines how many sites remain accessible. An ensemble reaction
requires each of its sites to be accessible independently, at fixed intrinsic kinetics.
Competitive adsorption determines the poison fraction when the poison exchanges with
the gas. Reactant-occupied sites count as unpoisoned. The pressure comparisons concern
residual activity at a fixed clean reference rate. Each species has positive adsorption
and desorption constants (`0 < ka i`, `0 < kd i`) and nonnegative pressure (`0 ≤ p i`).

Electronic promotion is a separate Arrhenius comparison at fixed coverage, temperature
and prefactor, with `0 < prefactor`, `0 < R` and `0 < T`. The geometric model excludes
reconstruction and bulk diffusion.

Reference: C. H. Bartholomew, Mechanisms of catalyst deactivation,
Applied Catalysis A 212 (2001), 17-60.
-/

namespace FormalChem.SurfaceAndCatalysis.SiteBlocking

noncomputable section

open Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir (coverage1)
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos)

/-- Each additional required site independently retains the unpoisoned fraction
of the previously active ensembles. -/
def ensembleRate (clean theta : ℝ) : ℕ → ℝ
  | 0 => clean
  | n + 1 => ensembleRate clean theta n * (1 - theta)

/-- The accessible count follows from partitioning the clean population into
accessible sites and sites permanently occupied by poison. -/
theorem accessibleSites_of_conservation {total accessible blocked theta : ℝ}
    (_htot : 0 < total) (_ht : theta ∈ Set.Icc 0 1)
    (hcount : accessible + blocked = total) (hblocked : blocked = theta * total) :
    accessible = (1 - theta) * total := by
  linarith only [hcount, hblocked]

theorem ensembleRate_eq (clean theta : ℝ) (m : ℕ) :
    ensembleRate clean theta m = clean * (1 - theta) ^ m := by
  induction m with
  | zero => simp [ensembleRate]
  | succ n ih => rw [ensembleRate, ih, pow_succ, mul_assoc]

theorem poisoningFactor_eq {clean : ℝ} (hc : 0 < clean) (theta : ℝ)
    (_ht : theta ∈ Set.Icc 0 1) (m : ℕ) :
    ensembleRate clean theta m / clean = (1 - theta) ^ m := by
  rw [ensembleRate_eq, mul_div_cancel_left₀ _ hc.ne']

theorem ensembleRate_strictAnti_coverage {clean : ℝ} {m : ℕ}
    (hc : 0 < clean) (hm : 0 < m) :
    StrictAntiOn (fun theta => ensembleRate clean theta m) (Set.Icc 0 1) := by
  intro x _ y hy hxy
  simp only [ensembleRate_eq]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (sub_lt_sub_left hxy 1) (sub_nonneg.mpr hy.2) hm.ne') hc

theorem ensembleRate_endpoints {clean : ℝ} {m : ℕ} (_hc : 0 < clean) (hm : 0 < m) :
    ensembleRate clean 0 m = clean ∧ ensembleRate clean 1 m = 0 := by
  simp [ensembleRate_eq, zero_pow hm.ne']

theorem ensembleRate_pos_iff {clean theta : ℝ} {m : ℕ} (hc : 0 < clean)
    (ht : theta ∈ Set.Icc 0 1) (hm : 0 < m) : 0 < ensembleRate clean theta m ↔ theta < 1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne ht.2 (fun he => by
      rw [he, (ensembleRate_endpoints hc hm).2] at h
      exact lt_irrefl _ h)
  · intro h
    rw [ensembleRate_eq]
    exact mul_pos hc (pow_pos (sub_pos.mpr h) _)

theorem ensembleRate_strictAnti_size {clean theta : ℝ} (hc : 0 < clean)
    (ht : theta ∈ Set.Ioo 0 1) : StrictAnti (ensembleRate clean theta) := by
  intro m n hmn
  simp only [ensembleRate_eq]
  exact mul_lt_mul_of_pos_left
    (pow_right_strictAnti₀ (sub_pos.mpr ht.2) (sub_lt_self 1 ht.1) hmn) hc

private theorem coverage_mem {kp ka p a : ℝ} (hkp : 0 < kp) (hka : 0 < ka)
    (hp : 0 ≤ p) (ha : 0 ≤ a) : coverage1 kp ka p a ∈ Set.Ico 0 1 := by
  unfold coverage1
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith [mul_nonneg hka.le ha])

private theorem balance_properties {ka kd p theta : Fin 2 → ℝ} {vacant : ℝ}
    (hka : ∀ i, 0 < ka i) (hkd : ∀ i, 0 < kd i) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, theta i) + vacant = 1)
    (hf : ∀ i, ka i * p i * vacant = kd i * theta i) :
    theta 0 = coverage1 (ka 0 / kd 0) (ka 1 / kd 1) (p 0) (p 1) ∧
    0 < 1 + ka 0 / kd 0 * p 0 + ka 1 / kd 1 * p 1 ∧ theta 0 ∈ Set.Ico 0 1 := by
  have heq := Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_of_siteBalance
    (fun i => (hkd i).ne') hs hf
  have hk (i) := div_pos (hka i) (hkd i)
  have hw (i) := mul_nonneg (hk i).le (hp i)
  refine ⟨heq, add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (hw 0)) (hw 1), ?_⟩
  rw [heq]
  exact coverage_mem (hk 0) (hk 1) (hp 0) (hp 1)

/-- Adsorption-desorption balance and site conservation fix the poison coverage. -/
theorem poisonCoverage_of_balance {ka kd p theta : Fin 2 → ℝ} {vacant : ℝ}
    (hka : ∀ i, 0 < ka i) (hkd : ∀ i, 0 < kd i) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, theta i) + vacant = 1)
    (hf : ∀ i, ka i * p i * vacant = kd i * theta i) :
    theta 0 = (ka 0 / kd 0 * p 0) / (1 + ka 0 / kd 0 * p 0 + ka 1 / kd 1 * p 1) :=
  (balance_properties hka hkd hp hs hf).1

/-- At balance the denominator is positive and poisoning leaves some sites available. -/
theorem poisonCoverage_of_balance_mem {ka kd p theta : Fin 2 → ℝ} {vacant : ℝ}
    (hka : ∀ i, 0 < ka i) (hkd : ∀ i, 0 < kd i) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, theta i) + vacant = 1)
    (hf : ∀ i, ka i * p i * vacant = kd i * theta i) :
    0 < 1 + ka 0 / kd 0 * p 0 + ka 1 / kd 1 * p 1 ∧ theta 0 ∈ Set.Ico 0 1 :=
  (balance_properties hka hkd hp hs hf).2

theorem poisonCoverage_strictMono_poisonPressure {kp ka a : ℝ} (hkp : 0 < kp)
    (hka : 0 < ka) (ha : 0 ≤ a) :
    StrictMonoOn (fun p => coverage1 kp ka p a) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  unfold coverage1
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_lt_mul_of_pos_left hxy (show 0 < kp * (1 + ka * a) by positivity)]

theorem poisonCoverage_strictAnti_reactantPressure {kp ka p : ℝ} (hkp : 0 < kp)
    (hka : 0 < ka) (hp : 0 < p) :
    StrictAntiOn (coverage1 kp ka p) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y _ hxy
  unfold coverage1
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy hka) _)

/-- A unit clean rate gives the residual activity as a special case. -/
theorem equilibriumRate_strictAnti_poisonPressure {clean kp ka a : ℝ} {m : ℕ}
    (hc : 0 < clean) (hm : 0 < m) (hkp : 0 < kp) (hka : 0 < ka) (ha : 0 ≤ a) :
    StrictAntiOn (fun p => ensembleRate clean (coverage1 kp ka p a) m) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply ensembleRate_strictAnti_coverage hc hm
    (Set.Ico_subset_Icc_self (coverage_mem hkp hka hx ha))
    (Set.Ico_subset_Icc_self (coverage_mem hkp hka hy ha))
  exact poisonCoverage_strictMono_poisonPressure hkp hka ha hx hy hxy

theorem equilibriumRate_strictMono_reactantPressure {clean kp ka p : ℝ} {m : ℕ}
    (hc : 0 < clean) (hm : 0 < m) (hkp : 0 < kp) (hka : 0 < ka) (hp : 0 < p) :
    StrictMonoOn (fun a => ensembleRate clean (coverage1 kp ka p a) m) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply ensembleRate_strictAnti_coverage hc hm
    (Set.Ico_subset_Icc_self (coverage_mem hkp hka hp.le hy))
    (Set.Ico_subset_Icc_self (coverage_mem hkp hka hp.le hx))
  exact poisonCoverage_strictAnti_reactantPressure hkp hka hp hx hy hxy

theorem equilibriumPoisoningFactor_eq {clean kp ka p a : ℝ} (hc : 0 < clean)
    (hkp : 0 < kp) (hka : 0 < ka) (hp : 0 ≤ p) (ha : 0 ≤ a) (m : ℕ) :
    ensembleRate clean (coverage1 kp ka p a) m / clean =
      ((1 + ka * a) / (1 + kp * p + ka * a)) ^ m := by
  have hd : 0 < 1 + kp * p + ka * a := by positivity
  rw [poisoningFactor_eq hc _ (Set.Ico_subset_Icc_self (coverage_mem hkp hka hp ha))]
  unfold coverage1
  congr 1
  field_simp [hd.ne']
  ring

/-- At fixed coverage, a barrier reduction multiplies the rate by a Boltzmann
factor. The multiplicative identity also holds on a fully poisoned surface. -/
theorem promotedRate_eq {prefactor energy drop R T theta : ℝ} (m : ℕ)
    (_hA : 0 < prefactor) (_hR : 0 < R) (_hT : 0 < T) (_ht : theta ∈ Set.Icc 0 1) :
    ensembleRate (arrhenius prefactor (energy - drop) R T) theta m =
      ensembleRate (arrhenius prefactor energy R T) theta m * Real.exp (drop / (R * T)) := by
  simp only [ensembleRate_eq, arrhenius, sub_div, neg_sub]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

theorem promotedRate_gt {prefactor energy drop R T theta : ℝ} (m : ℕ)
    (hA : 0 < prefactor) (hd : 0 < drop) (hR : 0 < R) (hT : 0 < T) (ht : theta ∈ Set.Ico 0 1) :
    ensembleRate (arrhenius prefactor energy R T) theta m <
      ensembleRate (arrhenius prefactor (energy - drop) R T) theta m := by
  rw [promotedRate_eq m hA hR hT (Set.Ico_subset_Icc_self ht)]
  apply lt_mul_of_one_lt_right
  · rw [ensembleRate_eq]
    exact mul_pos (arrhenius_pos hA) (pow_pos (sub_pos.mpr ht.2) m)
  · exact Real.one_lt_exp_iff.mpr (div_pos hd (mul_pos hR hT))

end
end FormalChem.SurfaceAndCatalysis.SiteBlocking
