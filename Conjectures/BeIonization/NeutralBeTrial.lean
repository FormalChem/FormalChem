import Mathlib

namespace BeIonization.NeutralBeTrial
noncomputable section

def moment (n : ℕ) (a : ℝ) : ℝ := n.factorial / a^(n+1)

def triangle (p q : ℕ) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (q+1), (q.choose k : ℝ) * moment (p+k) (a+b) * moment (q-k) b

def projection (α γ : ℝ) := 24 * α^3 / (α+γ)^4

-- Each primitive represents coefficient * r^degree * exp(-decay * r).
private abbrev Primitive := ℕ × ℝ × ℝ

private def radialMoment (l : List Primitive) (k : ℕ) : ℝ :=
  (l.map fun (n,a,b) => b * moment (n+k) a).sum

private def coulomb (l m : List Primitive) : ℝ :=
  (l.map fun (n,a,c) => (m.map fun (k,b,d) =>
    c*d * (triangle (n+2) (k+1) a b + triangle (k+2) (n+1) b a)).sum).sum

def slater1s22s2Energy (α γ : ℝ) : ℝ :=
  let c := projection α γ
  let f : List Primitive := [(0,2*α,1)]
  let g : List Primitive := [(2,2*γ,1),(1,α+γ,-2*c),(0,2*α,c^2)]
  let fg : List Primitive := [(1,α+γ,1),(0,2*α,-c)]
  let n₁ := radialMoment f 2
  let n₂ := radialMoment g 2
  -- Square of (1-γ*r)*exp(-γ*r) + c*α*exp(-α*r).
  let dg : List Primitive := [(0,2*γ,1),(1,2*γ,-2*γ),(2,2*γ,γ^2),
    (0,α+γ,2*c*α),(1,α+γ,-2*c*α*γ),(0,2*α,(c*α)^2)]
  let e₁ := α^2/2-4*α
  let e₂ := (radialMoment dg 2/2 - 4*radialMoment g 1)/n₂
  2*e₁ + 2*e₂ + coulomb f f/n₁^2 + 4*coulomb f g/(n₁*n₂)
    - 2*coulomb fg fg/(n₁*n₂) + coulomb g g/n₂^2

theorem orthogonality_moments :
    moment 3 (4+1) - projection 4 1 * moment 2 (2*4) = 0 := by
  norm_num [moment, projection, Nat.factorial]

open MeasureTheory Set

private theorem radial_integral (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ r : ℝ in Ioi 0, r^n * Real.exp (-(a*r)) = moment n a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n : ℝ)+1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h
  simpa [moment, div_pow, div_eq_mul_inv, mul_comm] using h

theorem orthogonality_1s_2s :
    ∫ r : ℝ in Ioi 0, r^2 * Real.exp (-(4*r)) *
      (r*Real.exp (-r) - projection 4 1 * Real.exp (-(4*r))) = 0 := by
  have he (r : ℝ) : r^2 * Real.exp (-(4*r)) *
      (r*Real.exp (-r) - projection 4 1 * Real.exp (-(4*r))) =
      r^3*Real.exp (-(5*r)) - projection 4 1 * (r^2*Real.exp (-(8*r))) := by
    rw [show -(5*r) = -(4*r)+(-r) by ring, show -(8*r) = -(4*r)+(-(4*r)) by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hi (n : ℕ) (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun r : ℝ => r^n*Real.exp (-(a*r))) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((radial_integral n a ha).trans_ne (show 0 < moment n a by unfold moment; positivity).ne')
  simp_rw [he]
  rw [integral_sub (hi 3 5 (by norm_num)) ((hi 2 8 (by norm_num)).const_mul _),
    integral_const_mul, radial_integral 3 5 (by norm_num), radial_integral 2 8 (by norm_num)]
  norm_num [moment, projection, Nat.factorial]

set_option maxHeartbeats 4000000 in
theorem slater1s22s2Energy_4_1_eq : slater1s22s2Energy 4 1 =
    -5340487529285657357740361 / 369386059221814466028288 := by
  norm_num [slater1s22s2Energy, projection, radialMoment, coulomb, triangle, moment,
    List.map, List.sum_cons, Finset.sum_range_succ, Nat.choose, Nat.factorial]

theorem neutral_be_upper_bound : slater1s22s2Energy 4 1 ≤ -(289/20 : ℝ) := by
  rw [slater1s22s2Energy_4_1_eq]
  norm_num

end
end BeIonization.NeutralBeTrial
