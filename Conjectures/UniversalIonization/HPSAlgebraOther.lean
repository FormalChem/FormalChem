import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Conjectures.UniversalIonization.HPSAlgebraOther

noncomputable def c_kin_s2 : ℝ :=
  (3 / 8 : ℝ) *
    ((22 * Real.sqrt 11) /
      (3 ^ ((5 : ℝ) / 3) * 5 ^ ((5 : ℝ) / 6) * (7 / Real.pi) ^ ((1 : ℝ) / 3))) *
    (Real.sqrt 5 * ((2 / (9 * Real.pi ^ 2)) * (1456 / 1000 : ℝ)) ^ ((1 : ℝ) / 3))

private theorem cube_third {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem c_kin_s2_lt : c_kin_s2 < 6284 / 10000 := by
  have hπ := Real.pi_gt_d4
  have hπ₀ := Real.pi_pos
  apply lt_of_pow_lt_pow_left₀ (n := 6) (by norm_num)
  unfold c_kin_s2
  simp only [mul_pow, div_pow, Real.sqrt_eq_rpow]
  simp (disch := positivity) only [← Real.rpow_mul_natCast]
  norm_num
  field_simp
  nlinarith only [sq_nonneg (Real.pi - 3.1415), hπ]

structure HPSAtomInputS2 (Z : ℝ) (N : ℕ) (α β β_rad : ℝ) : Prop where
  hN : 2 ≤ N
  hα_nonneg : 0 ≤ α
  hβ_radial : β_rad ≤ β
  hmeanfield : ∀ r : ℝ, 0 < r → r ≤ 1 →
    ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * (N : ℝ) * β - 1 / r ≤ α * ((N : ℝ) - 1)
  hkinetic : α * ((N : ℝ) - 1) < Z + c_kin_s2 * Z * ((N : ℝ) ^ (-(2 : ℝ) / 3))
  hlieb : (N : ℝ) < 2 * Z + 1

structure BGBBosonInputS2 (Z : ℝ) (N : ℕ) (α β β_rad C_IE D : ℝ) : Prop where
  hN : 2 ≤ N
  hα_nonneg : 0 ≤ α
  hβ_radial : β_rad ≤ β
  hCIE_pos : 0 < C_IE
  hD_nonneg : 0 ≤ D
  hmeanfield : ∀ r : ℝ, 0 < r → r ≤ 1 →
    ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * (N : ℝ) * β - 1 / r ≤ α * ((N : ℝ) - 1)
  hbgb_energy : α * ((N : ℝ) - 1) ≤
    Z + (3 / 4 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2)) *
      Real.sqrt (C_IE * Z ^ 3 + (D / Real.sqrt 2) * ((N : ℝ) ^ ((4 : ℝ) / 3)) * Z)
  hlieb : (N : ℝ) < 2 * Z + 1

/-- Optimize the quadratic loss and the reciprocal loss in the mean-field estimate. -/
theorem s2_discrete_lower_bound {N : ℕ} {κ β α : ℝ} (hκ : 0 < κ) (hβ : κ ≤ β)
    (hsize : 3 / 4 ≤ (N : ℝ) * κ)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * (N : ℝ) * β - 1 / r ≤ α * ((N : ℝ) - 1)) :
    (N : ℝ) * κ - (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * ((N : ℝ) * κ) ^ ((1 : ℝ) / 3)
      ≤ α * ((N : ℝ) - 1) := by
  let q := (4 * ((N : ℝ) * κ) / 3) ^ ((1 : ℝ) / 3)
  have hNκ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hκ.le
  have hq3 : q ^ 3 = 4 * ((N : ℝ) * κ) / 3 := cube_third (by positivity)
  have hq1 : 1 ≤ q := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by dsimp [q]; positivity)
    rw [hq3]
    linarith
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let r := 1 / q
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one hq).2 hq1
  have hfrac : 1 - 2 * r ^ 2 / 3 ≤ (r ^ 2 / 3 + 1) / (r ^ 2 + 1) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (r ^ 2)]
  have hmf := calc
    (1 - 2 * r ^ 2 / 3) * ((N : ℝ) * κ) - 1 / r
        ≤ ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * ((N : ℝ) * κ) - 1 / r := by gcongr
    _ ≤ ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * (N : ℝ) * β - 1 / r := by
      rw [← mul_assoc]; gcongr
    _ ≤ _ := hm r hr hr1
  have hscaled : (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * ((N : ℝ) * κ) ^ ((1 : ℝ) / 3)
      = 3 * q / 2 := by
    apply (pow_left_inj₀ (n := 3) (by positivity) (by positivity) (by decide)).mp
    rw [mul_pow, cube_third (by norm_num), cube_third hNκ, div_pow, mul_pow, hq3]
    ring
  rw [hscaled]
  refine le_trans (le_of_eq ?_) hmf
  dsimp only [r]
  field_simp
  linear_combination (-3 : ℝ) * hq3

structure HartreeInputS2 (Z N_h β β_rad : ℝ) : Prop where
  hZ_pos : 0 < Z
  hβ_radial : β_rad ≤ β
  hbt : N_h ≤ (5 / (4 * β)) * Z

theorem hartree_s2_bound_of_beta_ge {Z N_h β β_rad : ℝ}
    (hβ : (4327 / 5000 : ℝ) ≤ β_rad) (inp : HartreeInputS2 Z N_h β β_rad) :
    N_h ≤ (6250 / 4327 : ℝ) * Z := by
  have h := hβ.trans inp.hβ_radial
  refine inp.hbt.trans (mul_le_mul_of_nonneg_right ?_ inp.hZ_pos.le)
  apply (div_le_iff₀ (by linarith)).2
  linarith

private theorem fermion_correction {t : ℝ} (ht : 1 ≤ t) (hT : t ≤ 1.358) :
    1.574 * t + 0.6284 / t ^ 2 ≤ 2.87 * (4327 / 5000) := by
  have ht₀ : 0 < t := by linarith
  have hfactor : 0 ≤ 1.574 * 1.358 ^ 2 * t ^ 2 - 0.6284 * (1.358 + t) := by
    nlinarith only [sq_nonneg (t - 1), ht, hT]
  calc
    1.574 * t + 0.6284 / t ^ 2 ≤ (1.574 * 1.358 + 0.6284 / 1.358 ^ 2 : ℝ) := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hT) hfactor]
    _ ≤ _ := by norm_num

theorem hps_s2_fermion_bound_of_beta_ge {Z α β β_rad : ℝ} {N : ℕ}
    (hZ : 2 ≤ Z) (hβ : (4327 / 5000 : ℝ) ≤ β_rad) (inp : HPSAtomInputS2 Z N α β β_rad) :
    (N : ℝ) < (5000 / 4327 : ℝ) * Z + (287 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  let κ : ℝ := 4327 / 5000
  let t := ((N : ℝ) / Z) ^ ((1 : ℝ) / 3)
  let z := Z ^ ((1 : ℝ) / 3)
  have hZ₀ : 0 < Z := by linarith
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast inp.hN
  have hn : 0 < (N : ℝ) := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have ht3 : t ^ 3 = (N : ℝ) / Z := cube_third (by positivity)
  have hz3 : z ^ 3 = Z := cube_third hZ₀.le
  have hn3 : (t * z) ^ 3 = (N : ℝ) := by rw [mul_pow, ht3, hz3, div_mul_cancel₀ _ hZ₀.ne']
  by_cases hsmall : (N : ℝ) ≤ Z
  · change _ < _ + _ * z
    linarith
  have ht1 : 1 ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) ht.le
    rw [ht3]; apply (le_div_iff₀ hZ₀).2; linarith
  have hT : t ≤ 1.358 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [ht3]; apply (div_le_iff₀ hZ₀).2; linarith [inp.hlieb]
  have hsize : 3 / 4 ≤ (N : ℝ) * κ := by dsimp [κ]; linarith
  have hlo := s2_discrete_lower_bound (by norm_num : 0 < κ) (hβ.trans inp.hβ_radial)
    hsize inp.hmeanfield
  have hnroot : (N : ℝ) ^ ((1 : ℝ) / 3) = t * z := by
    rw [← hn3, ← Real.rpow_natCast_mul (by positivity)]; norm_num
  have hnneg : (N : ℝ) ^ (-(2 : ℝ) / 3) = (t * z) ^ (-(2 : ℤ)) := by
    rw [← hn3, ← Real.rpow_natCast_mul (by positivity)]; norm_num
  have hcoeff : (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ ((1 : ℝ) / 3) ≤ 1.574 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [mul_pow, cube_third (by norm_num), cube_third (by norm_num : 0 ≤ κ)]
    norm_num [κ]
  rw [Real.mul_rpow (by positivity) (by norm_num : 0 ≤ κ), hnroot] at hlo
  have hdisc : (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (t * z * κ ^ ((1 : ℝ) / 3))
      ≤ 1.574 * t * z := by
    convert mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ t * z by positivity) using 1 <;> ring
  have hk := inp.hkinetic
  have hkin : c_kin_s2 * Z * ((N : ℝ) ^ (-(2 : ℝ) / 3)) ≤ (0.6284 / t ^ 2) * z := by
    calc
      _ ≤ 0.6284 * Z * ((N : ℝ) ^ (-(2 : ℝ) / 3)) := by
        gcongr; linarith only [c_kin_s2_lt]
      _ = _ := by rw [hnneg, ← hz3]; simp only [zpow_neg, zpow_ofNat]; field_simp
  have htotal := mul_le_mul_of_nonneg_right (fermion_correction ht1 hT) hz.le
  dsimp only [κ] at hlo
  change _ < _ + _ * z
  linarith only [hlo, hdisc, hk, hkin, htotal]

private theorem witness_meanfield (r : ℝ) (hr : 0 < r) :
    (r ^ 2 / 3 + 1) / (r ^ 2 + 1) * (2 : ℝ) * 1 - 1 / r ≤ 2 * (2 - 1) := by
  have h : (r ^ 2 / 3 + 1) / (r ^ 2 + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2; nlinarith only [sq_nonneg r]
  linarith [one_div_pos.mpr hr]

theorem HPSAtomInputS2.nonempty_witness :
    ∃ (Z : ℝ) (N : ℕ) (α β β_rad : ℝ), 2 ≤ Z ∧ (4327 / 5000 : ℝ) ≤ β_rad ∧
      β_rad ≤ 1 ∧ HPSAtomInputS2 Z N α β β_rad := by
  refine ⟨12, 2, 2, 1, 1, by norm_num, by norm_num, le_rfl,
    by decide, by norm_num, le_rfl, ?_, ?_, by norm_num⟩
  · intro r hr _; exact_mod_cast witness_meanfield r hr
  · have hc : 0 ≤ c_kin_s2 := by unfold c_kin_s2; positivity
    have h := mul_nonneg (mul_nonneg hc (by norm_num : (0 : ℝ) ≤ 12))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 : ℝ) / 3))
    push_cast
    linarith

theorem BGBBosonInputS2.nonempty_witness :
    ∃ (Z : ℝ) (N : ℕ) (α β β_rad C_IE D : ℝ), 12 ≤ Z ∧ (4327 / 5000 : ℝ) ≤ β_rad ∧
      β_rad ≤ 1 ∧ C_IE ≤ 1242 / 10000 ∧ D ≤ 4433118 / 10000000 ∧
      BGBBosonInputS2 Z N α β β_rad C_IE D := by
  refine ⟨12, 2, 2, 1, 1, 1/10, 0, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
    by decide, by norm_num, le_rfl, by norm_num, le_rfl, ?_, ?_, by norm_num⟩
  · intro r hr _; exact_mod_cast witness_meanfield r hr
  · push_cast
    exact le_trans (by norm_num : (2 : ℝ) * (2 - 1) ≤ 12) (le_add_of_nonneg_right (by positivity))

private theorem sqrt_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b) ≤ a + b / (2 * a) := by
  have hsq := Real.sq_sqrt (show 0 ≤ a ^ 2 + b by positivity)
  calc
    _ ≤ (2 * a ^ 2 + b) / (2 * a) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (Real.sqrt (a ^ 2 + b) - a), hsq]
    _ = _ := by field_simp

/-- Sixth roots of the charge and of the ratio put all exponents over a common denominator. -/
private theorem bgb_energy_normalized {Z n C D E : ℝ} (hZ : 0 < Z) (hn : 0 < n)
    (hC : 0 < C) (hD : 0 ≤ D)
    (hE : E ≤ Z + (3 / 4 : ℝ) * n ^ (-(1 : ℝ) / 2) *
      Real.sqrt (C * Z ^ 3 + D / Real.sqrt 2 * n ^ ((4 : ℝ) / 3) * Z)) :
    E ≤ Z + (3 / 4 : ℝ) * Real.sqrt C / Real.sqrt (n / Z) * Z +
      (3 * D / (8 * Real.sqrt (2 * C))) * (n / Z) ^ ((5 : ℝ) / 6) * Z ^ ((1 : ℝ) / 3) := by
  let u := (n / Z) ^ ((1 : ℝ) / 6)
  let v := Z ^ ((1 : ℝ) / 6)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hu6 : u ^ 6 = n / Z := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hv6 : v ^ 6 = Z := by
    dsimp [v]; rw [← Real.rpow_mul_natCast hZ.le]; norm_num
  have hn6 : (u * v) ^ 6 = n := by rw [mul_pow, hu6, hv6, div_mul_cancel₀ _ hZ.ne']
  have hsC := Real.sq_sqrt hC.le
  have hsCpos := Real.sqrt_pos.2 hC
  let b := D / Real.sqrt 2 * (u * v) ^ 8 * v ^ 6
  have ht := sqrt_tangent (show 0 < Real.sqrt C * v ^ 9 by positivity)
    (show 0 ≤ b by dsimp [b]; positivity)
  have hsquare : (Real.sqrt C * v ^ 9) ^ 2 = C * (v ^ 6) ^ 3 := by
    rw [mul_pow, hsC]; ring
  rw [hsquare] at ht
  rw [← hn6, ← hv6] at hE
  simp (disch := positivity) only [← Real.rpow_natCast_mul] at hE
  norm_num at hE
  rw [← hu6, ← hv6, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (u ^ 6)]
  simp (disch := positivity) only [← Real.rpow_natCast_mul]
  norm_num
  refine hE.trans ?_
  calc
    _ ≤ v ^ 6 + (3 / 4 : ℝ) * (((u * v) ^ 3)⁻¹) *
        (Real.sqrt C * v ^ 9 + b / (2 * (Real.sqrt C * v ^ 9))) := by
      dsimp only [b] at ht ⊢
      gcongr
    _ = _ := by dsimp only [b]; field_simp; ring

theorem bgb_s2_boson_general_bound {Z α β β_rad C_IE D κ Cbar Dbar x0 : ℝ} {N : ℕ}
    (hZ : 0 < Z) (hκ : 0 < κ) (hβ : κ ≤ β_rad)
    (hCIE : C_IE ≤ Cbar) (hC : 0 < Cbar) (hD : D ≤ Dbar) (hDbar : 0 ≤ Dbar)
    (hx0 : 0 < x0)
    (hslope : 1 / κ + (3 / (4 * κ)) * Real.sqrt Cbar / Real.sqrt x0 ≤ x0)
    (hsize : 3 / 4 ≤ (N : ℝ) * κ) (inp : BGBBosonInputS2 Z N α β β_rad C_IE D) :
    (N : ℝ) < x0 * Z + ((3 * Dbar) / (8 * κ * Real.sqrt (2 * Cbar)) *
      (2 + 1 / Z) ^ ((5 : ℝ) / 6) + (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) *
      κ ^ (-(2 : ℝ) / 3) * (2 + 1 / Z) ^ ((1 : ℝ) / 3)) * Z ^ ((1 : ℝ) / 3) := by
  let x := (N : ℝ) / Z
  let L := 2 + 1 / Z
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast inp.hN
  have hn : 0 < (N : ℝ) := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hxL : x < L := by
    dsimp [x, L]; apply (div_lt_iff₀ hZ).2
    simpa [add_mul, hZ.ne'] using inp.hlieb
  have hL : 0 < L := hx.trans hxL
  have hE := bgb_energy_normalized hZ hn hC hDbar (inp.hbgb_energy.trans (by
    gcongr))
  change _ ≤ Z + _ / Real.sqrt x * Z + _ * x ^ _ * _ at hE
  have hlo := s2_discrete_lower_bound hκ (hβ.trans inp.hβ_radial) hsize inp.hmeanfield
  have hnκ : (N : ℝ) * κ = κ * (x * Z) := by dsimp [x]; rw [div_mul_cancel₀ _ hZ.ne']; ring
  rw [hnκ, Real.mul_rpow hκ.le (by positivity), Real.mul_rpow hx.le hZ.le] at hlo
  let A := (3 * Dbar) / (8 * κ * Real.sqrt (2 * Cbar))
  let B := (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ (-(2 : ℝ) / 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hκpow : κ ^ (-(2 : ℝ) / 3) * κ = κ ^ ((1 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ]; norm_num
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hCpos : 0 < Real.sqrt (2 * Cbar) := by positivity
  have hbound : (N : ℝ) ≤ (1 / κ + (3 / (4 * κ)) * Real.sqrt Cbar / Real.sqrt x) * Z +
      (A * x ^ ((5 : ℝ) / 6) + B * x ^ ((1 : ℝ) / 3)) * Z ^ ((1 : ℝ) / 3) := by
    apply le_of_mul_le_mul_right (a := κ) _ hκ
    rw [hnκ]
    calc
      _ ≤ Z + 3 / 4 * Real.sqrt Cbar / Real.sqrt x * Z +
          3 * Dbar / (8 * Real.sqrt (2 * Cbar)) * x ^ ((5 : ℝ) / 6) * Z ^ ((1 : ℝ) / 3) +
          (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (κ ^ ((1 : ℝ) / 3) *
            (x ^ ((1 : ℝ) / 3) * Z ^ ((1 : ℝ) / 3))) := by linarith only [hlo, hE]
      _ = _ := by
        dsimp only [A, B]; rw [← hκpow]; field_simp; ring
  change (N : ℝ) < x0 * Z + (A * L ^ _ + B * L ^ _) * _
  by_cases hsmall : x ≤ x0
  · have hnx : (N : ℝ) ≤ x0 * Z := (div_le_iff₀ hZ).mp hsmall
    exact hnx.trans_lt (lt_add_of_pos_right _ (by positivity))
  have hs : Real.sqrt x0 ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hsmall))
  have hlead : 1 / κ + (3 / (4 * κ)) * Real.sqrt Cbar / Real.sqrt x ≤ x0 := by
    refine le_trans ?_ hslope
    gcongr
  have hrem : A * x ^ ((5 : ℝ) / 6) + B * x ^ ((1 : ℝ) / 3) <
      A * L ^ ((5 : ℝ) / 6) + B * L ^ ((1 : ℝ) / 3) := by
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le hxL.le (by norm_num)) hA)
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxL (by norm_num)) hB)
  exact hbound.trans_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hlead hZ.le)
    (mul_lt_mul_of_pos_right hrem (by positivity)))

private theorem bgb_certified_slope :
    1 / (4327 / 5000 : ℝ) + 3 / (4 * (4327 / 5000)) * Real.sqrt (1242 / 10000) /
      Real.sqrt (14126 / 10000) ≤ 14126 / 10000 := by
  have hc : Real.sqrt (1242 / 10000) ≤ 0.35243 := Real.sqrt_le_iff.mpr (by norm_num)
  have hx : (1.18852 : ℝ) ≤ Real.sqrt (14126 / 10000) := Real.le_sqrt_of_sq_le (by norm_num)
  calc
    _ ≤ 1 / (4327 / 5000 : ℝ) + 3 / (4 * (4327 / 5000)) * 0.35243 / 1.18852 := by gcongr
    _ ≤ _ := by norm_num

private theorem bgb_conditional_at_cutoff {Z α β β_rad C_IE D Z₀ a b K : ℝ} {N : ℕ}
    (hZ₀ : 0 < Z₀) (hZ : Z₀ ≤ Z)
    (hβ : (4327 / 5000 : ℝ) ≤ β_rad) (hCIE : C_IE ≤ 1242 / 10000)
    (hD : D ≤ 4433118 / 10000000) (inp : BGBBosonInputS2 Z N α β β_rad C_IE D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha6 : (2 + 1 / Z₀) ^ 5 ≤ a ^ 6)
    (hb3 : 2 + 1 / Z₀ ≤ b ^ 3) (hK : 0.38544 * a + 1.818 * b ≤ K) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + K * Z ^ ((1 : ℝ) / 3) := by
  have hZpos := hZ₀.trans_le hZ
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast inp.hN
  have hgen := bgb_s2_boson_general_bound hZpos (by norm_num) hβ hCIE (by norm_num)
    hD (by norm_num) (by norm_num) bgb_certified_slope (by linarith) inp
  let L := 2 + 1 / Z
  have hL : 0 < L := by dsimp [L]; positivity
  have hcut : L ≤ 2 + 1 / Z₀ := by dsimp only [L]; gcongr
  have h5 : L ^ ((5 : ℝ) / 6) ≤ a := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) ha
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
    exact le_trans (pow_le_pow_left₀ hL.le hcut 5) ha6
  have h1 : L ^ ((1 : ℝ) / 3) ≤ b := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hb
    rw [cube_third hL.le]
    exact hcut.trans hb3
  have hroot : (0.49839 : ℝ) ≤ Real.sqrt (2 * (1242 / 10000)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hA : 3 * (4433118 / 10000000) /
      (8 * (4327 / 5000) * Real.sqrt (2 * (1242 / 10000))) ≤ 0.38544 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hroot]
  have hB : (9 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (4327 / 5000 : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1.818 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [mul_pow, cube_third (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  refine hgen.trans_le (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (le_trans ?_ hK) (show 0 ≤ Z ^ ((1 : ℝ) / 3) by positivity)))
  change _ * L ^ ((5 : ℝ) / 6) + _ * L ^ ((1 : ℝ) / 3) ≤ _
  exact add_le_add (mul_le_mul hA h5 (by positivity) (by norm_num))
    (mul_le_mul hB h1 (by positivity) (by norm_num))

theorem bgb_s2_boson_conditional_Z10 {Z α β β_rad C_IE D : ℝ} {N : ℕ}
    (hZ : 10 ≤ Z) (hβ : (4327 / 5000 : ℝ) ≤ β_rad) (hCIE : C_IE ≤ 1242 / 10000)
    (hD : D ≤ 4433118 / 10000000) (inp : BGBBosonInputS2 Z N α β β_rad C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3044 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  bgb_conditional_at_cutoff (a := 1.85574) (b := 1.28058) (by norm_num) hZ hβ hCIE hD inp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bgb_s2_boson_conditional_Z12 {Z α β β_rad C_IE D : ℝ} {N : ℕ}
    (hZ : 12 ≤ Z) (hβ : (4327 / 5000 : ℝ) ≤ β_rad) (hCIE : C_IE ≤ 1242 / 10000)
    (hD : D ≤ 4433118 / 10000000) (inp : BGBBosonInputS2 Z N α β β_rad C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3033 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  bgb_conditional_at_cutoff (a := 1.84346) (b := 1.27719) (by norm_num) hZ hβ hCIE hD inp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Conjectures.UniversalIonization.HPSAlgebraOther
