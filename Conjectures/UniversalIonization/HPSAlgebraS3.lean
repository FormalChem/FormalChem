import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Conjectures.UniversalIonization.HPSAlgebraS3

private noncomputable def root (x : ℝ) := x ^ ((1 : ℝ) / 3)

private lemma root_pos {x : ℝ} (hx : 0 < x) : 0 < root x :=
  Real.rpow_pos_of_pos hx _

private lemma root_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow hx h (by norm_num)

private lemma root_cube {x : ℝ} (hx : 0 ≤ x) : root x ^ 3 = x := by
  rw [root, ← Real.rpow_mul_natCast hx]
  norm_num

private lemma two_thirds {x : ℝ} (hx : 0 ≤ x) : x ^ ((2 : ℝ) / 3) = root x ^ 2 := by
  rw [root, ← Real.rpow_mul_natCast hx]
  norm_num

private lemma neg_two_thirds {x : ℝ} (hx : 0 ≤ x) : x ^ (-(2 : ℝ) / 3) = 1 / root x ^ 2 := by
  rw [neg_div, Real.rpow_neg hx, two_thirds hx, one_div]

private lemma neg_third {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 3) = 1 / root x := by
  simp only [neg_div, Real.rpow_neg hx, one_div, root]

noncomputable def c_kin_s3 : ℝ :=
  (4 / Real.sqrt 3) * ((2 * (1456 / 1000 : ℝ) / 9) ^ ((1 : ℝ) / 3))

private theorem kinetic_pos : 0 < c_kin_s3 := by unfold c_kin_s3; positivity

theorem c_kin_s3_lt : c_kin_s3 < 15855 / 10000 := by
  have hc : 0 ≤ c_kin_s3 := kinetic_pos.le
  apply (pow_lt_pow_iff_left₀ hc (by norm_num) (by decide : (6 : ℕ) ≠ 0)).mp
  change ((4 / Real.sqrt 3) * root (2 * (1456 / 1000) / 9)) ^ 6 < _
  rw [mul_pow, div_pow, show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by norm_num), show root _ ^ 6 = (root (2 * (1456 / 1000) / 9) ^ 3) ^ 2 by ring,
      root_cube (by norm_num)]
  norm_num

structure HPSAtomInputS3 (Z : ℝ) (N : ℕ) (α β β_rad : ℝ) : Prop where
  hN : 2 ≤ N
  hα_nonneg : 0 ≤ α
  hβ_radial : β_rad ≤ β
  hmeanfield : ∀ r : ℝ, 0 < r → r ≤ 1 →
    (1 + r ^ 2) * (N : ℝ) * β ≤
      (1 + 2 * r ^ 2 + r ^ 4 / 5) * (α * ((N : ℝ) - 1) + 1 / r) +
      r ^ 2 * (1 / 5 + r / 35 + (168 / 625) * r ^ 2) * (α * ((N : ℝ) - 1))
  hkinetic : α * ((N : ℝ) - 1) < Z + c_kin_s3 * Z * ((N : ℝ) ^ (-(2 : ℝ) / 3))
  hlieb : (N : ℝ) < 2 * Z + 1

private lemma denominator_bound {r : ℝ} (_hr : 0 ≤ r) :
    (1 - r ^ 2) * (1 + 2 * r ^ 2 + r ^ 4 / 5) ≤ 1 + r ^ 2 := by
  linarith only [show 0 ≤ 9 * r ^ 4 + r ^ 6 by positivity]

private lemma remainder_bound {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * (1 / 5 + r / 35 + 168 / 625 * r ^ 2) ≤ (r ^ 2 / 5 + r ^ 3 / 35) * (1 + 2 * r ^ 2 + r ^ 4 / 5) := by
  linarith only [show 0 ≤ 82 / 625 * r ^ 4 + 2 / 35 * r ^ 5 + 1 / 25 * r ^ 6 + 1 / 175 * r ^ 7 by positivity]

private theorem meanfield_bound {Z α β β_rad κ r : ℝ} {N : ℕ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hκ : 0 < κ) (hκβ : κ ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (1 - r ^ 2) * N * κ - 1 / r <
      (1 + r ^ 2 / 5 + r ^ 3 / 35) * (Z + c_kin_s3 * Z * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast inp.hN
  have ha := mul_nonneg inp.hα_nonneg (show 0 ≤ (N : ℝ) - 1 by linarith)
  have hleft := mul_le_mul_of_nonneg_right (denominator_bound hr.le)
    (show 0 ≤ (N : ℝ) * κ by positivity)
  have hβ := mul_le_mul_of_nonneg_left (hκβ.trans inp.hβ_radial)
    (show 0 ≤ (1 + r ^ 2) * (N : ℝ) by positivity)
  have hright := mul_le_mul_of_nonneg_right (remainder_bound hr.le) ha
  have hcleared : ((1 - r ^ 2) * N * κ - 1 / r) * (1 + 2 * r ^ 2 + r ^ 4 / 5) ≤
      ((1 + r ^ 2 / 5 + r ^ 3 / 35) * (α * ((N : ℝ) - 1))) * (1 + 2 * r ^ 2 + r ^ 4 / 5) := by
    linarith only [hleft, hβ, inp.hmeanfield r hr hr1, hright]
  exact (le_of_mul_le_mul_right hcleared (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left inp.hkinetic (by positivity))

theorem HPSAtomInputS3.nonempty_witness :
    ∃ (Z : ℝ) (N : ℕ) (α β β_rad : ℝ), 4 ≤ Z ∧ (2297 / 2500 : ℝ) ≤ β_rad ∧
      β_rad ≤ 1 ∧ HPSAtomInputS3 Z N α β β_rad := by
  refine ⟨10, 10, 9 / 10, 92 / 100, 92 / 100, by norm_num, by norm_num, by norm_num,
    by decide, by norm_num, le_rfl, ?_, ?_, by norm_num⟩
  · intro r hr _
    have h : (1 + r ^ 2) * (92 / 10) ≤ (1 + 2 * r ^ 2) * (81 / 10 + 1 / r) := by
      field_simp
      nlinarith only [sq_nonneg (r - 11 / 40), pow_nonneg hr.le 3]
    calc
      _ = (1 + r ^ 2) * (92 / 10) := by push_cast; ring
      _ ≤ _ := h
      _ ≤ _ := by
        push_cast
        linarith only [show 0 ≤ r ^ 4 / 5 * (81 / 10 + 1 / r) +
                            r ^ 2 * (1 / 5 + r / 35 + 168 / 625 * r ^ 2) * (81 / 10) by positivity]
  · have hc := kinetic_pos
    push_cast
    linarith only [show 0 < c_kin_s3 * 10 * (10 : ℝ) ^ (-(2 : ℝ) / 3) by positivity]

private lemma root_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    root (x / y) = root x / root y := Real.div_rpow hx hy _

private lemma optimal_coefficient :
    1 / root (5 / 12) + 6 / 5 * root (5 / 12) ^ 2 = 3 * root (3 / 10) := by
  let l := root (5 / 12)
  let b := root (3 / 10)
  have hl : 0 < l := root_pos (by norm_num)
  have hl3 : l ^ 3 = 5 / 12 := root_cube (by norm_num)
  have hb3 : b ^ 3 = 3 / 10 := root_cube (by norm_num)
  have hprod : b * l = 1 / 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun x : ℝ => x ^ 3)).injective
    change (b * l) ^ 3 = (1 / 2 : ℝ) ^ 3
    rw [mul_pow, hl3, hb3]
    norm_num
  change 1 / l + 6 / 5 * l ^ 2 = 3 * b
  field_simp
  linarith only [hl3, hprod]

/-- Apply the mean-field inequality at the optimizing radius and bound its two mixed terms. -/
private lemma optimize_radius {Z t u k c : ℝ} (ht : 0 < t) (hu : 0 < u) (hu1 : 1 ≤ u)
    (hut : u ≤ t) (hZt : Z ≤ t ^ 3) (hc : 0 ≤ c)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (1 - r ^ 2) * t ^ 3 - 1 / r < (1 + r ^ 2 / 5 + r ^ 3 / 35) * (Z + c * Z * k ^ 2 / t ^ 2)) :
    t ^ 3 < Z + 3 * root (3 / 10) * t + c * Z * k ^ 2 / t ^ 2 + 1 / 84 +
      c / 5 * root (5 / 12) ^ 2 * k ^ 2 / u + c / 84 * k ^ 2 / u ^ 2 := by
  let l := root (5 / 12)
  have hl : 0 < l := root_pos (by norm_num)
  have hl3 : l ^ 3 = 5 / 12 := root_cube (by norm_num)
  have hl1 : l < 1 := lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    (by rw [hl3]; norm_num)
  let r := l / t
  have hr : 0 < r := div_pos hl ht
  have hr1 : r < 1 := (div_lt_one ht).mpr (hl1.trans_le (hu1.trans hut))
  let d := r ^ 2 / 5 + r ^ 3 / 35
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcor := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hZt (show 0 ≤ 1 + c * k ^ 2 / t ^ 2 by positivity)) hd
  have hraw : t ^ 3 < Z + c * Z * k ^ 2 / t ^ 2 + 1 / r + r ^ 2 * t ^ 3 + d * (t ^ 3 * (1 + c * k ^ 2 / t ^ 2)) := by
    dsimp only [d] at hcor ⊢
    linear_combination (hm r hr hr1.le) + hcor
  have hterms : 1 / r + r ^ 2 * t ^ 3 + d * (t ^ 3 * (1 + c * k ^ 2 / t ^ 2)) =
      (1 / l + 6 / 5 * l ^ 2) * t + l ^ 3 / 35 + c / 5 * l ^ 2 * k ^ 2 / t + c * l ^ 3 / 35 * k ^ 2 / t ^ 2 := by
    dsimp only [r, d]
    field_simp
    ring
  have hcoef : 1 / l + 6 / 5 * l ^ 2 = 3 * root (3 / 10) := optimal_coefficient
  rw [hcoef, hl3] at hterms
  have hfirst : c / 5 * l ^ 2 * k ^ 2 / t ≤ c / 5 * l ^ 2 * k ^ 2 / u := by gcongr
  have hsecond : c / 84 * k ^ 2 / t ^ 2 ≤ c / 84 * k ^ 2 / u ^ 2 := by gcongr
  change t ^ 3 < Z + 3 * root (3 / 10) * t + c * Z * k ^ 2 / t ^ 2 + 1 / 84 +
    c / 5 * l ^ 2 * k ^ 2 / u + c / 84 * k ^ 2 / u ^ 2
  linear_combination hraw + hterms + hfirst + hsecond

theorem hps_s3_bound_of_beta_ge {Z α β β_rad κ : ℝ} {N : ℕ} (hZ : 1 ≤ Z)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκβ : κ ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (N : ℝ) < (1 / κ) * Z +
      (3 * ((3 / 10 : ℝ) ^ ((1 : ℝ) / 3)) * κ ^ (-(2 : ℝ) / 3) *
          ((N : ℝ) / Z) ^ ((1 : ℝ) / 3) +
        c_kin_s3 * (1 / κ) * ((N : ℝ) / Z) ^ (-(2 : ℝ) / 3)) * Z ^ ((1 : ℝ) / 3) +
      (1 / (84 * κ)) +
      (c_kin_s3 / 5) * ((5 / 12 : ℝ) ^ ((2 : ℝ) / 3)) * κ ^ (-(1 : ℝ) / 3) *
        Z ^ (-(1 : ℝ) / 3) +
      (c_kin_s3 / 84) * κ ^ (-(1 : ℝ) / 3) * Z ^ (-(2 : ℝ) / 3) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast inp.hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hz0 : 0 < Z := hκ0.trans_le (hκ1.trans hZ)
  have hc := kinetic_pos
  by_cases hsmall : (N : ℝ) * κ ≤ Z
  · have h : (N : ℝ) ≤ 1 / κ * Z := by rw [one_div_mul_eq_div]; exact (le_div_iff₀ hκ0).mpr hsmall
    apply lt_of_le_of_lt h
    have hx : 0 < (N : ℝ) / Z := div_pos hn0 hz0
    linarith only [show 0 <
      (3 * ((3 / 10 : ℝ) ^ ((1 : ℝ) / 3)) * κ ^ (-(2 : ℝ) / 3) *
        ((N : ℝ) / Z) ^ ((1 : ℝ) / 3) + c_kin_s3 * (1 / κ) * ((N : ℝ) / Z) ^ (-(2 : ℝ) / 3)) *
        Z ^ ((1 : ℝ) / 3) by positivity,
      show 0 < 1 / (84 * κ) by positivity,
      show 0 < c_kin_s3 / 5 * ((5 / 12 : ℝ) ^ ((2 : ℝ) / 3)) * κ ^ (-(1 : ℝ) / 3) * Z ^ (-(1 : ℝ) / 3) by positivity,
      show 0 < c_kin_s3 / 84 * κ ^ (-(1 : ℝ) / 3) * Z ^ (-(2 : ℝ) / 3) by positivity]
  let v := root N
  let k := root κ
  let u := root Z
  let t := v * k
  have hv : 0 < v := root_pos hn0
  have hk : 0 < k := root_pos hκ0
  have hu : 0 < u := root_pos hz0
  have ht : 0 < t := mul_pos hv hk
  have hv3 : v ^ 3 = N := root_cube hn0.le
  have hk3 : k ^ 3 = κ := root_cube hκ0.le
  have hu3 : u ^ 3 = Z := root_cube hz0.le
  have ht3 : t ^ 3 = N * κ := by dsimp only [t]; rw [mul_pow, hv3, hk3]
  have hZt : Z ≤ t ^ 3 := ht3 ▸ (lt_of_not_ge hsmall).le
  have hu1 : 1 ≤ u := le_of_pow_le_pow_left₀ (n := 3) (by decide) hu.le (by simpa [hu3])
  have hut : u ≤ t := le_of_pow_le_pow_left₀ (n := 3) (by decide) ht.le (hu3 ▸ hZt)
  have hnp : (N : ℝ) ^ (-(2 : ℝ) / 3) = k ^ 2 / t ^ 2 := by
    rw [neg_two_thirds hn0.le]
    change 1 / v ^ 2 = k ^ 2 / (v * k) ^ 2
    field_simp
  have hopt := optimize_radius (k := k) ht hu hu1 hut hZt hc.le (by
    intro r hr hr1
    have h := meanfield_bound hr hr1 hκ0 hκβ inp
    rw [hnp] at h
    rw [ht3]
    convert! h using 1 <;> ring)
  apply lt_of_mul_lt_mul_right _ hκ0.le
  rw [← ht3]
  apply hopt.trans_le
  rw [neg_two_thirds hκ0.le, neg_two_thirds (div_pos hn0 hz0).le, neg_two_thirds hz0.le,
      neg_third hκ0.le, neg_third hz0.le, two_thirds (by norm_num : (0 : ℝ) ≤ 5 / 12)]
  change _ ≤ (1 / κ * Z + (3 * root (3 / 10) * (1 / k ^ 2) * root ((N : ℝ) / Z) +
    c_kin_s3 * (1 / κ) * (1 / root ((N : ℝ) / Z) ^ 2)) * u + 1 / (84 * κ) +
    c_kin_s3 / 5 * root (5 / 12) ^ 2 * (1 / k) * (1 / u) + c_kin_s3 / 84 * (1 / k) * (1 / u ^ 2)) * κ
  rw [root_div hn0.le hz0.le]
  change _ ≤ (1 / κ * Z + (3 * root (3 / 10) * (1 / k ^ 2) * (v / u) +
    c_kin_s3 * (1 / κ) * (1 / (v / u) ^ 2)) * u + 1 / (84 * κ) +
    c_kin_s3 / 5 * root (5 / 12) ^ 2 * (1 / k) * (1 / u) + c_kin_s3 / 84 * (1 / k) * (1 / u ^ 2)) * κ
  rw [← hk3, ← hu3]
  dsimp only [t]
  apply le_of_eq
  field_simp
  ring

private noncomputable def leading (κ x : ℝ) :=
  3 * root (3 / 10) / root κ ^ 2 * root x + c_kin_s3 / κ / root x ^ 2

private noncomputable def correction (κ z : ℝ) :=
  1 / (84 * κ) / root z + c_kin_s3 / 5 * root (5 / 12) ^ 2 / root κ / root z ^ 2 +
    c_kin_s3 / 84 / root κ / root z ^ 3

/-- After the cube-root substitution, the two terms are linear and convex, respectively. -/
theorem hps_s3_endpoint_bound {A B a x b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    A * x ^ ((1 : ℝ) / 3) + B * x ^ (-(2 : ℝ) / 3) ≤
    max (A * a ^ ((1 : ℝ) / 3) + B * a ^ (-(2 : ℝ) / 3)) (A * b ^ ((1 : ℝ) / 3) + B * b ^ (-(2 : ℝ) / 3)) := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => A * t + B * t ^ (-2 : ℤ)) :=
    ((convexOn_id (convex_Ioi _)).smul hA.le).add ((convexOn_zpow (-2 : ℤ)).smul hB.le)
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  have h := hconv.le_max_of_mem_Icc (x := root a) (y := root b) (z := root x)
    (root_pos ha) (root_pos hb)
    ⟨root_mono ha.le hax, root_mono hx.le hxb⟩
  rw [neg_two_thirds ha.le, neg_two_thirds hx.le, neg_two_thirds hb.le]
  simpa only [one_div, zpow_neg, zpow_ofNat, root] using h

private theorem compact_of_endpoints {Z α β β_rad κ z C : ℝ} {N : ℕ} (hz : 1 ≤ z)
    (hZ : z ≤ Z) (hk : 0 < κ) (hk1 : κ ≤ 1) (hβ : κ ≤ β_rad)
    (inp : HPSAtomInputS3 Z N α β β_rad)
    (hC : 0 < C)
    (hleft : leading κ (1 / κ) + correction κ z ≤ C)
    (hright : leading κ (2 + 1 / z) + correction κ z ≤ C) :
    (N : ℝ) < 1 / κ * Z + C * Z ^ ((1 : ℝ) / 3) := by
  have hzp : 0 < z := by linarith
  have hZp := hzp.trans_le hZ
  have hu := root_pos hZp
  have hu₀ := root_pos hzp
  have hroot := root_mono hzp.le hZ
  have hkr := root_pos hk
  have hl := root_pos (by norm_num : (0 : ℝ) < 5 / 12)
  have hp := root_pos (by norm_num : (0 : ℝ) < 3 / 10)
  have hc := kinetic_pos
  by_cases hsmall : (N : ℝ) * κ ≤ Z
  · have h := (le_div_iff₀ hk).mpr hsmall
    rw [one_div_mul_eq_div]
    exact lt_of_le_of_lt h (lt_add_of_pos_right _ (mul_pos hC hu))
  let x := (N : ℝ) / Z
  have hxa : 1 / κ ≤ x := by
    apply (le_div_iff₀ hZp).mpr
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hk).mpr (lt_of_not_ge hsmall).le
  have hxb : x ≤ 2 + 1 / z := by
    calc x ≤ (2 * Z + 1) / Z := (div_le_div_iff_of_pos_right hZp).mpr inp.hlieb.le
         _ = 2 + 1 / Z := by field_simp
         _ ≤ _ := by gcongr
  have hxp := (one_div_pos.mpr hk).trans_le hxa
  have hbp := hxp.trans_le hxb
  have hends := hps_s3_endpoint_bound (A := 3 * root (3 / 10) / root κ ^ 2)
    (B := c_kin_s3 / κ) (by positivity) (by positivity) (one_div_pos.mpr hk) hxa hxb
  rw [neg_two_thirds hxp.le, neg_two_thirds (one_div_pos.mpr hk).le,
    neg_two_thirds hbp.le] at hends
  have hlead : leading κ x ≤ max (leading κ (1 / κ)) (leading κ (2 + 1 / z)) := by
    simpa only [leading, div_eq_mul_inv, one_mul, root] using hends
  have hcorr : correction κ Z ≤ correction κ z := by unfold correction; gcongr
  have hbudget : leading κ x + correction κ Z ≤ C := by
    apply (add_le_add hlead hcorr).trans
    simpa only [max_add_add_right] using max_le hleft hright
  have hgen := hps_s3_bound_of_beta_ge (hz.trans hZ) hk hk1 hβ inp
  have hgen' : (N : ℝ) < 1 / κ * Z + (leading κ x + correction κ Z) * root Z := by
    apply hgen.trans_le
    rw [neg_two_thirds hk.le, neg_two_thirds hxp.le, neg_two_thirds hZp.le,
      neg_third hk.le, neg_third hZp.le, two_thirds (by norm_num : (0 : ℝ) ≤ 5 / 12)]
    dsimp only [leading, correction]
    change 1 / κ * Z + (3 * root (3 / 10) * (1 / root κ ^ 2) * root x +
      c_kin_s3 * (1 / κ) * (1 / root x ^ 2)) * root Z + 1 / (84 * κ) +
      c_kin_s3 / 5 * root (5 / 12) ^ 2 * (1 / root κ) * (1 / root Z) +
      c_kin_s3 / 84 * (1 / root κ) * (1 / root Z ^ 2) ≤ _
    apply le_of_eq
    field_simp
    ring
  exact hgen'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hbudget hu.le) _)

/-- A rational budget at one endpoint. Each root enclosure is checked by cubing. -/
private lemma certified_endpoint {κ z x C kl zl xl xu : ℝ}
    (hk : 0 < κ) (hz : 0 < z) (hx : 0 < x)
    (hkl : 0 < kl) (hzl : 0 < zl) (hxl : 0 < xl) (hxu : 0 < xu)
    (hk3 : kl ^ 3 ≤ κ) (hz3 : zl ^ 3 ≤ z) (hxl3 : xl ^ 3 ≤ x) (hxu3 : x ≤ xu ^ 3)
    (hbudget : 3 * (66944 / 100000) / kl ^ 2 * xu + (15855 / 10000) / κ / xl ^ 2 +
      (1 / (84 * κ) / zl + (15855 / 10000) / 5 * (74691 / 100000) ^ 2 / kl / zl ^ 2 +
        (15855 / 10000) / 84 / kl / zl ^ 3) ≤ C) :
    leading κ x + correction κ z ≤ C := by
  have lower {a b : ℝ} (hb : 0 < b) (h : a ^ 3 ≤ b) : a ≤ root b :=
    le_of_pow_le_pow_left₀ (n := 3) (by decide) (root_pos hb).le ((root_cube hb.le).symm ▸ h)
  have upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b ^ 3) : root a ≤ b :=
    le_of_pow_le_pow_left₀ (n := 3) (by decide) hb.le ((root_cube ha.le).symm ▸ h)
  have hk' := lower hk hk3
  have hz' := lower hz hz3
  have hx' := lower hx hxl3
  have hx'' := upper hx hxu hxu3
  have ha : root (3 / 10) ≤ 66944 / 100000 := upper (by norm_num) (by norm_num) (by norm_num)
  have hl : root (5 / 12) ≤ 74691 / 100000 := upper (by norm_num) (by norm_num) (by norm_num)
  have hapos := root_pos (by norm_num : (0 : ℝ) < 3 / 10)
  have hlpos := root_pos (by norm_num : (0 : ℝ) < 5 / 12)
  have hkpos := root_pos hk
  have hzpos := root_pos hz
  have hxpos := root_pos hx
  have hc := kinetic_pos
  have hc' := c_kin_s3_lt.le
  apply le_trans _ hbudget
  unfold leading correction
  gcongr

theorem hps_s3_compact_Z4 {Z α β β_rad : ℝ} {N : ℕ}
    (hZ : 4 ≤ Z) (hβ : (2297 / 2500 : ℝ) ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (391 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  have h := compact_of_endpoints (z := 4) (C := 391 / 100) (by norm_num) hZ
    (by norm_num) (by norm_num) hβ inp (by norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 158740 / 100000)
        (xl := 102863 / 100000) (xu := 102864 / 100000) <;> norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 158740 / 100000)
        (xl := 131037 / 100000) (xu := 131038 / 100000) <;> norm_num)
  convert! h using 1
  norm_num

theorem hps_s3_compact_Z2 {Z α β β_rad : ℝ} {N : ℕ}
    (hZ : 2 ≤ Z) (hβ : (2297 / 2500 : ℝ) ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (396 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  have h := compact_of_endpoints (z := 2) (C := 396 / 100) (by norm_num) hZ
    (by norm_num) (by norm_num) hβ inp (by norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 125992 / 100000)
        (xl := 102863 / 100000) (xu := 102864 / 100000) <;> norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 125992 / 100000)
        (xl := 135720 / 100000) (xu := 135721 / 100000) <;> norm_num)
  convert! h using 1
  norm_num

theorem hps_s3_compact_Z1 {Z α β β_rad : ℝ} {N : ℕ}
    (hZ : 1 ≤ Z) (hβ : (2297 / 2500 : ℝ) ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (N : ℝ) < (2500 / 2297 : ℝ) * Z + (411 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  have h := compact_of_endpoints (z := 1) (C := 411 / 100) (by norm_num) hZ
    (by norm_num) (by norm_num) hβ inp (by norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 1)
        (xl := 102863 / 100000) (xu := 102864 / 100000) <;> norm_num)
    (by
      apply certified_endpoint (kl := 97216 / 100000) (zl := 1)
        (xl := 144224 / 100000) (xu := 144225 / 100000) <;> norm_num)
  convert! h using 1
  norm_num

theorem hps_s3_compact_m1_Z4 {Z α β β_rad : ℝ} {N : ℕ}
    (hZ : 4 ≤ Z) (hβ : (91 / 100 : ℝ) ≤ β_rad) (inp : HPSAtomInputS3 Z N α β β_rad) :
    (N : ℝ) < (100 / 91 : ℝ) * Z + (393 / 100 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  have h := compact_of_endpoints (z := 4) (C := 393 / 100) (by norm_num) hZ
    (by norm_num) (by norm_num) hβ inp (by norm_num)
    (by
      apply certified_endpoint (kl := 96905 / 100000) (zl := 158740 / 100000)
        (xl := 103193 / 100000) (xu := 103194 / 100000) <;> norm_num)
    (by
      apply certified_endpoint (kl := 96905 / 100000) (zl := 158740 / 100000)
        (xl := 131037 / 100000) (xu := 131038 / 100000) <;> norm_num)
  convert! h using 1
  norm_num

end Conjectures.UniversalIonization.HPSAlgebraS3
