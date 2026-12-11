import Conjectures.UniversalIonization.CertC1
import Conjectures.UniversalIonization.CertC2
import Conjectures.UniversalIonization.CertC3
import Conjectures.UniversalIonization.HPSAlgebraS3
import Conjectures.UniversalIonization.HPSAlgebraOther

namespace Conjectures.UniversalIonization.MainTheorems

open CertC1 CertC2 CertC3 HPSAlgebraS3 HPSAlgebraOther CosineSOSCore

theorem fermion_ionization_s3_m1_Z4 {Z α β : ℝ} {N : ℕ}
    (hZ : 4 ≤ Z) (inp : HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (100 / 91 : ℝ) * Z + (393 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  hps_s3_compact_m1_Z4 hZ betaRad_s3_ge_c1 inp

theorem fermion_ionization_s3_m6_Z4 {Z α β : ℝ} {N : ℕ}
    (hZ : 4 ≤ Z) (inp : HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (391 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  hps_s3_compact_Z4 hZ betaRad_s3_ge_c2 inp

theorem fermion_ionization_s3_m6_Z2 {Z α β : ℝ} {N : ℕ}
    (hZ : 2 ≤ Z) (inp : HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (396 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  hps_s3_compact_Z2 hZ betaRad_s3_ge_c2 inp

theorem fermion_ionization_s3_m6_Z1 {Z α β : ℝ} {N : ℕ}
    (hZ : 1 ≤ Z) (inp : HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (411 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  hps_s3_compact_Z1 hZ betaRad_s3_ge_c2 inp

theorem fermion_ionization_s2_m4_Z2 {Z α β : ℝ} {N : ℕ}
    (hZ : 2 ≤ Z) (inp : HPSAtomInputS2 Z N α β (betaRad 2)) :
    (N : ℝ) < (5000 / 4327 : ℝ) * Z + (287 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  hps_s2_fermion_bound_of_beta_ge hZ betaRad_s2_ge_c3 inp

theorem boson_ionization_s2_m4_conditional_Z10 {Z α β C_IE D : ℝ} {N : ℕ}
    (hZ : 10 ≤ Z) (hCIE : C_IE ≤ 1242 / 10000) (hD : D ≤ 4433118 / 10000000)
    (inp : BGBBosonInputS2 Z N α β (betaRad 2) C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3044 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  bgb_s2_boson_conditional_Z10 hZ betaRad_s2_ge_c3 hCIE hD inp

theorem boson_ionization_s2_m4_conditional_Z12 {Z α β C_IE D : ℝ} {N : ℕ}
    (hZ : 12 ≤ Z) (hCIE : C_IE ≤ 1242 / 10000) (hD : D ≤ 4433118 / 10000000)
    (inp : BGBBosonInputS2 Z N α β (betaRad 2) C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3033 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  bgb_s2_boson_conditional_Z12 hZ betaRad_s2_ge_c3 hCIE hD inp

theorem hartree_ionization_s2_m4 {Z N_h β : ℝ}
    (inp : HartreeInputS2 Z N_h β (betaRad 2)) :
    N_h ≤ (6250 / 4327 : ℝ) * Z :=
  hartree_s2_bound_of_beta_ge betaRad_s2_ge_c3 inp

theorem fermion_s3_interface_nonempty :
    ∃ (Z : ℝ) (N : ℕ) (α β : ℝ), 4 ≤ Z ∧ HPSAtomInputS3 Z N α β (betaRad 3) := by
  refine ⟨10, 10, 9 / 10, 1, by norm_num, by decide, by norm_num, betaRad_le_one 3,
    ?_, ?_, by norm_num⟩
  · intro r hr _
    have h : (1 + r ^ 2) * 10 ≤ (1 + 2 * r ^ 2) * (81 / 10 + 1 / r) := by
      field_simp
      nlinarith only [sq_nonneg (r - 19 / 40), pow_nonneg hr.le 3]
    push_cast
    linarith only [h, show 0 ≤ r ^ 4 / 5 * (81 / 10 + 1 / r) +
      r ^ 2 * (1 / 5 + r / 35 + 168 / 625 * r ^ 2) * (81 / 10) by positivity]
  · push_cast
    have hc : 0 ≤ c_kin_s3 := by unfold c_kin_s3; positivity
    linarith only [show 0 ≤ c_kin_s3 * 10 * (10 : ℝ) ^ (-(2 : ℝ) / 3) by positivity]

private theorem witness_s2_meanfield (r : ℝ) (hr : 0 < r) :
    ((r ^ 2 / 3 + 1) / (r ^ 2 + 1)) * 2 * 1 - 1 / r ≤ 2 * (2 - 1) := by
  have h : (r ^ 2 / 3 + 1) / (r ^ 2 + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith only [sq_nonneg r]
  linarith only [h, one_div_pos.mpr hr]

theorem fermion_s2_interface_nonempty :
    ∃ (Z : ℝ) (N : ℕ) (α β : ℝ), 2 ≤ Z ∧ HPSAtomInputS2 Z N α β (betaRad 2) := by
  refine ⟨12, 2, 2, 1, by norm_num, by decide, by norm_num, betaRad_le_one 2,
    ?_, ?_, by norm_num⟩
  · intro r hr _
    exact_mod_cast witness_s2_meanfield r hr
  · push_cast
    have hc : 0 ≤ c_kin_s2 := by unfold c_kin_s2; positivity
    linarith only [show 0 ≤ c_kin_s2 * 12 * (2 : ℝ) ^ (-(2 : ℝ) / 3) by positivity]

theorem boson_s2_interface_nonempty :
    ∃ (Z : ℝ) (N : ℕ) (α β C_IE D : ℝ), 12 ≤ Z ∧ C_IE ≤ 1242 / 10000 ∧
      D ≤ 4433118 / 10000000 ∧ BGBBosonInputS2 Z N α β (betaRad 2) C_IE D := by
  refine ⟨12, 2, 2, 1, 1 / 10, 0, le_rfl, by norm_num, by norm_num,
    by decide, by norm_num, betaRad_le_one 2, by norm_num, le_rfl, ?_, ?_, by norm_num⟩
  · intro r hr _
    exact_mod_cast witness_s2_meanfield r hr
  · push_cast
    exact le_trans (by norm_num : (2 : ℝ) * (2 - 1) ≤ 12) (le_add_of_nonneg_right (by positivity))

private theorem bound_of_N_le_one {Z c1 c2 : ℝ} {N : ℕ}
    (hN : N ≤ 1) (hZ : 1 ≤ Z) (hc1 : 1 ≤ c1) (hc2 : 0 < c2) :
    (N : ℝ) < c1 * Z + c2 * Z ^ ((1 : ℝ) / 3) := by
  have hN' : (N : ℝ) ≤ 1 := by exact_mod_cast hN
  have hZpos : 0 < Z := by linarith
  have hZ13 : 0 < Z ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hZpos _
  have hc1Z : 1 ≤ c1 * Z := by nlinarith
  have hterm : 0 < c2 * Z ^ ((1 : ℝ) / 3) := mul_pos hc2 hZ13
  linarith

theorem fermion_ionization_s3_m1_Z4_allN {Z : ℝ} {N : ℕ} (hZ : 4 ≤ Z)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (100 / 91 : ℝ) * Z + (393 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact fermion_ionization_s3_m1_Z4 hZ inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

theorem fermion_ionization_s3_m6_Z4_allN {Z : ℝ} {N : ℕ} (hZ : 4 ≤ Z)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (391 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact fermion_ionization_s3_m6_Z4 hZ inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

theorem fermion_ionization_s3_m6_Z2_allN {Z : ℝ} {N : ℕ} (hZ : 2 ≤ Z)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (396 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact fermion_ionization_s3_m6_Z2 hZ inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

theorem fermion_ionization_s3_m6_Z1_allN {Z : ℝ} {N : ℕ} (hZ : 1 ≤ Z)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, HPSAtomInputS3 Z N α β (betaRad 3)) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (411 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact fermion_ionization_s3_m6_Z1 hZ inp
  · exact bound_of_N_le_one (by omega) hZ (by norm_num) (by norm_num)

theorem fermion_ionization_s2_m4_Z2_allN {Z : ℝ} {N : ℕ} (hZ : 2 ≤ Z)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, HPSAtomInputS2 Z N α β (betaRad 2)) :
    (N : ℝ) < (5000 / 4327 : ℝ) * Z + (287 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact fermion_ionization_s2_m4_Z2 hZ inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

theorem boson_ionization_s2_m4_conditional_Z10_allN {Z C_IE D : ℝ} {N : ℕ}
    (hZ : 10 ≤ Z) (hCIE : C_IE ≤ 1242 / 10000) (hD : D ≤ 4433118 / 10000000)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, BGBBosonInputS2 Z N α β (betaRad 2) C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3044 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact boson_ionization_s2_m4_conditional_Z10 hZ hCIE hD inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

theorem boson_ionization_s2_m4_conditional_Z12_allN {Z C_IE D : ℝ} {N : ℕ}
    (hZ : 12 ≤ Z) (hCIE : C_IE ≤ 1242 / 10000) (hD : D ≤ 4433118 / 10000000)
    (h_ge2 : 2 ≤ N → ∃ α β : ℝ, BGBBosonInputS2 Z N α β (betaRad 2) C_IE D) :
    (N : ℝ) < (14126 / 10000 : ℝ) * Z + (3033 / 1000 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  by_cases hN : 2 ≤ N
  · rcases h_ge2 hN with ⟨α, β, inp⟩
    exact boson_ionization_s2_m4_conditional_Z12 hZ hCIE hD inp
  · exact bound_of_N_le_one (by omega) (by linarith) (by norm_num) (by norm_num)

end Conjectures.UniversalIonization.MainTheorems
