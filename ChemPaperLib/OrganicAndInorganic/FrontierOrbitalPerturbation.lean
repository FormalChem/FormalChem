import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frontier-orbital perturbation in a single donor–acceptor channel

## ModelAssumptions

Fixed geometry, real orthonormal fragment orbitals, a doubly occupied donor and
an empty acceptor. The one-electron Hamiltonian has diagonal entries E and E+g
and off-diagonal entry v. The closed-shell background is represented by a
nonnegative effective occupied-shell overlap penalty and a screened point-charge
energy (Coulomb units). Both backgrounds are held fixed during orbital mixing.
The single-contact approximation factors v into a contact integral and two
local orbital coefficients. Site rankings concern this interaction energy in
a common series; other contributions to activation barriers are outside the model.

Reference: Fleming, *Frontier Orbitals and Organic Chemical Reactions*, chapter 2.
-/

noncomputable section

namespace ChemPaperLib.OrganicAndInorganic.FrontierOrbitalPerturbation

structure ModelAssumptions where
  homo : ℝ
  lumo : ℝ
  coupling : ℝ
  penalty : ℝ
  occupiedOverlap : ℝ
  donorCharge : ℝ
  acceptorCharge : ℝ
  dielectric : ℝ
  distance : ℝ
  energy_order : homo < lumo
  penalty_nonneg : 0 ≤ penalty
  dielectric_pos : 0 < dielectric
  distance_pos : 0 < distance

variable (M : ModelAssumptions)

def gap := M.lumo - M.homo
def repulsion := M.penalty * M.occupiedOverlap ^ 2
def electrostatic := M.donorCharge * M.acceptorCharge / (M.dielectric * M.distance)

/-- Positive sign denotes an energy gain per electron. -/
def stabilization (g v : ℝ) := v ^ 2 / g

/-- Quadratic mixing functional for the two spin partners, with amplitude t. -/
def trialEnergy (t : ℝ) :=
  repulsion M + electrostatic M + 2 * (gap M * t ^ 2 + 2 * M.coupling * t)

theorem closedShell_nonneg : 0 ≤ repulsion M :=
  mul_nonneg M.penalty_nonneg (sq_nonneg _)

theorem electrostatic_attractive_iff :
    electrostatic M < 0 ↔ M.donorCharge * M.acceptorCharge < 0 := by
  unfold electrostatic
  rw [div_lt_iff₀ (mul_pos M.dielectric_pos M.distance_pos), zero_mul]

private theorem gap_pos : 0 < gap M := sub_pos.mpr M.energy_order

/-- Completing the square separates the minimized energy and its mixing penalty. -/
theorem klopmanSalem_decomposition (t : ℝ) :
    trialEnergy M t = repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling
      + 2 * gap M * (t + M.coupling / gap M) ^ 2 := by
  unfold trialEnergy stabilization
  field_simp [(gap_pos M).ne']
  ring

theorem mixing_minimum (t : ℝ) :
    trialEnergy M (-(M.coupling / gap M)) =
      repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling ∧
    trialEnergy M (-(M.coupling / gap M)) ≤ trialEnergy M t := by
  rw [klopmanSalem_decomposition M (-(M.coupling / gap M)), klopmanSalem_decomposition M t]
  simp only [neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact ⟨True.intro, le_add_of_nonneg_right (mul_nonneg (by linarith [gap_pos M]) (sq_nonneg _))⟩

theorem stabilization_strictAnti_gap {g₁ g₂ v : ℝ} (hg : 0 < g₁) (hlt : g₁ < g₂)
    (hv : v ≠ 0) : stabilization g₂ v < stabilization g₁ v := by
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hv) hg hlt

/-- Orbital control against the magnitude of the electrostatic interaction. -/
theorem orbital_control_iff :
    |electrostatic M| < 2 * stabilization (gap M) M.coupling ↔
      gap M * |electrostatic M| < 2 * M.coupling ^ 2 := by
  unfold stabilization
  rw [← mul_div_assoc, lt_div_iff₀ (gap_pos M), mul_comm]

/-- Splitting and downward shift for the exact two-state Hamiltonian. -/
def splitting (g v : ℝ) := Real.sqrt (g ^ 2 + 4 * v ^ 2)
def lowering (g v : ℝ) := (splitting g v - g) / 2

private theorem splitting_sq (g v : ℝ) :
    splitting g v ^ 2 = g ^ 2 + 4 * v ^ 2 := Real.sq_sqrt (by positivity)

theorem secular_roots (E g v x : ℝ) :
    (E - x) * (E + g - x) - v ^ 2 = 0 ↔
      x = E - lowering g v ∨ x = E + g + lowering g v := by
  have hf : (E - x) * (E + g - x) - v ^ 2 =
      (x - (E - lowering g v)) * (x - (E + g + lowering g v)) := by
    unfold lowering
    nlinarith only [splitting_sq g v]
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem exact_splitting (E g v : ℝ) :
    (E + g + lowering g v) - (E - lowering g v) = splitting g v := by
  unfold lowering
  ring

theorem degenerate_splitting (v : ℝ) :
    splitting 0 v = 2 * |v| ∧
    Filter.Tendsto (fun g => splitting g v) (nhds 0) (nhds (2 * |v|)) := by
  have hs := splitting_sq 0 v
  have hn : 0 ≤ splitting 0 v := Real.sqrt_nonneg _
  have h : splitting 0 v = 2 * |v| := by nlinarith [sq_abs v, abs_nonneg v]
  refine ⟨h, ?_⟩
  rw [← h]
  exact (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).continuousAt

private theorem lowering_balance (g v : ℝ) :
    lowering g v * (g + lowering g v) = v ^ 2 := by
  unfold lowering
  nlinarith only [splitting_sq g v]

private theorem lowering_nonneg (g v : ℝ) : 0 ≤ lowering g v := by
  have hn : 0 ≤ splitting g v := Real.sqrt_nonneg _
  unfold lowering
  nlinarith [splitting_sq g v, sq_nonneg v]

theorem perturbation_error {g : ℝ} (hg : 0 < g) (v : ℝ) :
    stabilization g v - lowering g v = lowering g v ^ 2 / g := by
  unfold stabilization
  field_simp [hg.ne']
  nlinarith only [lowering_balance g v]

/-- The fourth-order bound on the second-order approximation error is per electron.
For a doubly occupied donor, the total error is twice the single-electron error. -/
theorem fourth_order_bound {g : ℝ} (hg : 0 < g) (v : ℝ) :
    0 ≤ stabilization g v - lowering g v ∧
      stabilization g v - lowering g v ≤ v ^ 4 / g ^ 3 := by
  have he := perturbation_error hg v
  have h0 : 0 ≤ lowering g v ^ 2 / g := by positivity
  have hle : lowering g v ≤ stabilization g v := by linarith
  have hs := pow_le_pow_left₀ (lowering_nonneg g v) hle 2
  rw [he]
  refine ⟨h0, ?_⟩
  calc
    _ ≤ (stabilization g v) ^ 2 / g := div_le_div_of_nonneg_right hs hg.le
    _ = _ := by unfold stabilization; ring

/-- For nonzero coupling the relative overestimate reaches 100% precisely when
the squared coupling reaches twice the squared unperturbed gap. -/
theorem breakdown_boundary {g v : ℝ} (hg : 0 < g) (hv : v ≠ 0) :
    2 * lowering g v ≤ stabilization g v ↔ 2 * g ^ 2 ≤ v ^ 2 := by
  have hb := lowering_balance g v
  have hp : 0 < lowering g v := by
    refine lt_of_le_of_ne (lowering_nonneg g v) ?_
    intro h
    rw [← h, zero_mul] at hb
    exact (sq_pos_of_ne_zero hv).ne hb
  unfold stabilization
  rw [le_div_iff₀ hg]
  constructor
  · intro h
    have hprod : 0 ≤ lowering g v * (lowering g v - g) := by nlinarith only [h, hb]
    have hdiff := nonneg_of_mul_nonneg_right hprod hp
    nlinarith [mul_nonneg hdiff (show 0 ≤ lowering g v + 2*g by linarith)]
  · intro h
    by_contra! hbad
    have hdiff : 0 < g - lowering g v := by
      by_contra! hn
      nlinarith [mul_nonneg hp.le (show 0 ≤ lowering g v - g by linarith)]
    nlinarith [mul_pos hdiff (show 0 < lowering g v + 2*g by linarith)]

/-- Common contact integral, local coefficients and a site-specific energy gap. -/
def siteScore (a b g : ℝ) := a ^ 2 * b ^ 2 / g

theorem site_factorization (k a b g : ℝ) :
    stabilization g (k * a * b) = k ^ 2 * siteScore a b g := by
  unfold stabilization siteScore
  ring

theorem site_maximum_iff {ι : Type*} (a b g : ι → ℝ) (k : ℝ) (hk : k ≠ 0) (i : ι)
    (_hg : ∀ j, 0 < g j) :
    (∀ j, stabilization (g j) (k * a j * b j) ≤ stabilization (g i) (k * a i * b i)) ↔
      ∀ j, siteScore (a j) (b j) (g j) ≤ siteScore (a i) (b i) (g i) := by
  simp only [site_factorization, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)]

theorem model_exists : ∃ M : ModelAssumptions, 0 < repulsion M ∧ electrostatic M < 0 ∧
    0 < stabilization (gap M) M.coupling ∧ |M.coupling| < gap M := by
  refine ⟨⟨0, 4, 1, 1, 1/2, 1, -1, 2, 2, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  norm_num [repulsion, electrostatic, stabilization, gap]

theorem modelAssumptions_bridge :
    0 < gap M ∧ 0 ≤ repulsion M ∧
    trialEnergy M (-(M.coupling / gap M)) =
      repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling ∧
    0 ≤ stabilization (gap M) M.coupling - lowering (gap M) M.coupling ∧
    (electrostatic M < 0 ↔ M.donorCharge * M.acceptorCharge < 0) :=
  ⟨gap_pos M, closedShell_nonneg M, (mixing_minimum M 0).1,
    (fourth_order_bound (gap_pos M) M.coupling).1, electrostatic_attractive_iff M⟩

end ChemPaperLib.OrganicAndInorganic.FrontierOrbitalPerturbation
