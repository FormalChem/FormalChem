import Mathlib

open scoped BigOperators
open MeasureTheory

namespace Conjectures.UniversalIonization.CosineSOSCore

noncomputable def witnessH (bExp : Nat) (κ : ℝ) (terms : List (ℝ × ℝ)) (u : ℝ) : ℝ :=
  ((1 - κ) / 2) * Real.exp u - (κ / 2) * Real.exp (-u) +
  (1 / 2) * Real.exp (-(bExp : ℝ) * u) - (terms.map (fun cw => cw.1 * Real.cos (cw.2 * u))).sum

noncomputable def phi3 (w r : ℝ) : ℝ := if 0 < r then r * Real.cos (w * Real.log r) else 0
noncomputable def psi3 (w r : ℝ) : ℝ := if 0 < r then r * Real.sin (w * Real.log r) else 0
noncomputable def phi2 (w r : ℝ) : ℝ :=
  if 0 < r then Real.sqrt r * Real.cos ((w / 2) * Real.log r) else 0
noncomputable def psi2 (w r : ℝ) : ℝ :=
  if 0 < r then Real.sqrt r * Real.sin ((w / 2) * Real.log r) else 0

noncomputable def radialKernel (s : Nat) (r t : ℝ) : ℝ := (r ^ s + t ^ s) / (2 * max r t)

private noncomputable def featureSum (terms : List (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  (terms.map (fun cw => cw.1 * (f cw.2 r * f cw.2 t + g cw.2 r * g cw.2 t))).sum

private lemma featureSum_comm (terms) (f g : ℝ → ℝ → ℝ) (r t : ℝ) :
    featureSum terms f g r t = featureSum terms f g t r := by
  unfold featureSum
  simp_rw [mul_comm (f _ r) (f _ t), mul_comm (g _ r) (g _ t)]

private lemma scaled_cosines (terms : List (ℝ × ℝ)) (p q a b : ℝ) :
    (terms.map (fun cw => cw.1 * ((p * Real.cos (cw.2 * a)) * (q * Real.cos (cw.2 * b)) +
      (p * Real.sin (cw.2 * a)) * (q * Real.sin (cw.2 * b))))).sum =
    (p * q) * (terms.map (fun cw => cw.1 * Real.cos (cw.2 * (a - b)))).sum := by
  induction terms with
  | nil => simp
  | cons cw tail ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_sub, Real.cos_sub]
    ring

private lemma scaled_witness {b : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH b κ terms u)
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (p * q) * (terms.map (fun cw => cw.1 * Real.cos (cw.2 * (Real.log p - Real.log q)))).sum ≤
      (p * q) * (((1 - κ) / 2) * (p / q) - (κ / 2) * (q / p) + (1 / 2) * (q / p)^b) := by
  have hp := hq.trans_le hqp
  have hu := hH (Real.log p - Real.log q) (sub_nonneg.mpr (Real.log_le_log hq hqp))
  unfold witnessH at hu
  rw [neg_sub, neg_mul, ← mul_neg, neg_sub] at hu
  rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_sub, Real.exp_log hp, Real.exp_log hq] at hu
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hu) (mul_nonneg hp.le hq.le)

private lemma featureSum_zero_right (terms : List (ℝ × ℝ)) (f g : ℝ → ℝ → ℝ)
    (hf : ∀ w, f w 0 = 0) (hg : ∀ w, g w 0 = 0) (r : ℝ) :
    featureSum terms f g r 0 = 0 := by
  simp [featureSum, hf, hg]

private lemma ordered_pointwise_s3 {κ : ℝ} {terms : List (ℝ × ℝ)} (hκ1 : κ ≤ 1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 κ terms u) {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    featureSum terms phi3 psi3 r t ≤ radialKernel 3 r t - κ * (r^2 + t^2) / 2 := by
  unfold radialKernel
  rw [max_eq_left htr]
  rcases ht.eq_or_lt with h | ht
  · subst t
    rw [featureSum_zero_right terms phi3 psi3 (by simp [phi3]) (by simp [psi3])]
    rcases htr.eq_or_lt with h | hr
    · subst r
      norm_num
    · field_simp [hr.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) (pow_nonneg hr.le 3)]
  have hr := ht.trans_le htr
  unfold featureSum
  simp only [phi3, psi3, ite_eq_left hr, ite_eq_left ht, scaled_cosines]
  apply (scaled_witness hH ht htr).trans
  apply le_of_eq
  field_simp
  ring

private lemma ordered_pointwise_s2 {κ : ℝ} {terms : List (ℝ × ℝ)} (hκ1 : κ ≤ 1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 κ terms u) {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    featureSum terms phi2 psi2 r t ≤ radialKernel 2 r t - κ * (r + t) / 2 := by
  unfold radialKernel
  rw [max_eq_left htr]
  rcases ht.eq_or_lt with h | ht
  · subst t
    rw [featureSum_zero_right terms phi2 psi2 (by simp [phi2]) (by simp [psi2])]
    rcases htr.eq_or_lt with h | hr
    · subst r
      norm_num
    · field_simp [hr.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) (sq_nonneg r)]
  have hr := ht.trans_le htr
  have hp := Real.sqrt_pos.2 hr
  have hq := Real.sqrt_pos.2 ht
  have angle (x : ℝ) (hx : 0 ≤ x) (w : ℝ) : (w / 2) * Real.log x = w * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx]
    ring
  unfold featureSum
  simp only [phi2, psi2, ite_eq_left hr, ite_eq_left ht, angle r hr.le, angle t ht.le, scaled_cosines]
  apply (scaled_witness hH hq (Real.sqrt_le_sqrt htr)).trans
  apply le_of_eq
  generalize hpv : Real.sqrt r = p at *
  generalize hqv : Real.sqrt t = q at *
  have hpr : p^2 = r := hpv ▸ Real.sq_sqrt hr.le
  have hqt : q^2 = t := hqv ▸ Real.sq_sqrt ht.le
  rw [← hpr, ← hqt]
  field_simp
  ring

theorem pointwise_cosine_sos_s3 {κ : ℝ} {terms : List (ℝ × ℝ)} (hκ1 : κ ≤ 1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 κ terms u)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (terms.map (fun cw => cw.1 * (phi3 cw.2 r * phi3 cw.2 t + psi3 cw.2 r * psi3 cw.2 t))).sum ≤
      radialKernel 3 r t - κ * (r ^ 2 + t ^ 2) / 2 := by
  change featureSum terms phi3 psi3 r t ≤ _
  rcases le_total t r with h | h
  · exact ordered_pointwise_s3 hκ1 hH ht h
  · rw [featureSum_comm]
    simpa [radialKernel, max_comm, add_comm] using ordered_pointwise_s3 hκ1 hH hr h

theorem pointwise_cosine_sos_s2 {κ : ℝ} {terms : List (ℝ × ℝ)} (hκ1 : κ ≤ 1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 κ terms u)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (terms.map (fun cw => cw.1 * (phi2 cw.2 r * phi2 cw.2 t + psi2 cw.2 r * psi2 cw.2 t))).sum ≤
      radialKernel 2 r t - κ * (r + t) / 2 := by
  change featureSum terms phi2 psi2 r t ≤ _
  rcases le_total t r with h | h
  · exact ordered_pointwise_s2 hκ1 hH ht h
  · rw [featureSum_comm]
    simpa [radialKernel, max_comm, add_comm] using ordered_pointwise_s2 hκ1 hH hr h

private lemma featureSum_full_nonneg {N : ℕ} {terms : List (ℝ × ℝ)}
    (hc : ∀ cw ∈ terms, 0 ≤ cw.1) (f g : ℝ → ℝ → ℝ) (r : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, featureSum terms f g (r i) (r j) := by
  induction terms with
  | nil => simp [featureSum]
  | cons cw tail ih =>
    have hcw := hc cw (by simp)
    have htail := ih (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    have hsplit (i j : Fin N) :
        featureSum (cw :: tail) f g (r i) (r j) =
          cw.1 * (f cw.2 (r i) * f cw.2 (r j) + g cw.2 (r i) * g cw.2 (r j)) +
          featureSum tail f g (r i) (r j) := rfl
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact add_nonneg (mul_nonneg hcw (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))) htail

private lemma featureSum_diag {terms : List (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ} {r m : ℝ}
    (h : ∀ w, f w r ^ 2 + g w r ^ 2 = m) :
    featureSum terms f g r r = (terms.map Prod.fst).sum * m := by
  induction terms with
  | nil => simp [featureSum]
  | cons cw tail ih =>
    change cw.1 * (_ + _) + featureSum tail f g r r = _
    rw [← sq, ← sq, h, ih]
    simp [add_mul]

private lemma trig_norm (a x : ℝ) :
    (a * Real.cos x)^2 + (a * Real.sin x)^2 = a^2 := by
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private lemma diag3 (w r : ℝ) (hr : 0 ≤ r) : phi3 w r ^ 2 + psi3 w r ^ 2 = r ^ 2 := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [phi3, psi3]
  · simpa [phi3, psi3, h] using trig_norm r (w * Real.log r)

private lemma diag2 (w r : ℝ) (hr : 0 ≤ r) : phi2 w r ^ 2 + psi2 w r ^ 2 = r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [phi2, psi2]
  · simp only [phi2, psi2, ite_eq_left h, trig_norm, Real.sq_sqrt h.le]

private lemma discrete_bounds {N : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hc : ∀ cw ∈ terms, 0 ≤ cw.1) (f g : ℝ → ℝ → ℝ) (r m : Fin N → ℝ)
    (K : Fin N → Fin N → ℝ)
    (hpt : ∀ i j, featureSum terms f g (r i) (r j) ≤ K i j - κ * (m i + m j) / 2)
    (hdiag : ∀ i w, f w (r i)^2 + g w (r i)^2 = m i) :
    κ * (N : ℝ) * (∑ i, m i) ≤ ∑ i, ∑ j, K i j ∧
    (κ * ((N : ℝ) - 1) - (terms.map Prod.fst).sum) * (∑ i, m i) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, K i j := by
  let A (i j : Fin N) := featureSum terms f g (r i) (r j) + (κ / 2) * (m i + m j)
  have hAK (i j) : A i j ≤ K i j := by dsimp [A]; linarith [hpt i j]
  have havg : (∑ i, ∑ j, (κ / 2) * (m i + m j)) = κ * N * (∑ i, m i) := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
    ring
  have hfull : κ * N * (∑ i, m i) ≤ ∑ i, ∑ j, A i j := by
    simp only [A, Finset.sum_add_distrib, havg]
    linarith [featureSum_full_nonneg hc f g r]
  have hdiagSum : (∑ i, A i i) = ((terms.map Prod.fst).sum + κ) * (∑ i, m i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A]
    rw [featureSum_diag (hdiag i)]
    ring
  have hsplit : (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) + (∑ i, A i i) =
      ∑ i, ∑ j, A i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_erase_add _ _ (Finset.mem_univ i))
  constructor
  · exact hfull.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hAK i j)
  · apply le_trans _ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hAK i j)
    rw [hdiagSum] at hsplit
    linarith only [hfull, hsplit]

theorem discrete_sum_full_s3 {N : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 κ terms u) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    κ * (N : ℝ) * (∑ i : Fin N, (r i) ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, radialKernel 3 (r i) (r j) :=
  (discrete_bounds hc phi3 psi3 r (fun i => (r i) ^ 2) _ (fun i j =>
    pointwise_cosine_sos_s3 hκ1 hH (r i) (r j) (hr i) (hr j)) (fun i w => diag3 w (r i) (hr i))).1

theorem discrete_sum_offdiag_s3 {N : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 κ terms u) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (κ * ((N : ℝ) - 1) - (terms.map Prod.fst).sum) * (∑ i : Fin N, (r i) ^ 2) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, radialKernel 3 (r i) (r j) :=
  (discrete_bounds hc phi3 psi3 r (fun i => (r i) ^ 2) _ (fun i j =>
    pointwise_cosine_sos_s3 hκ1 hH (r i) (r j) (hr i) (hr j)) (fun i w => diag3 w (r i) (hr i))).2

theorem discrete_sum_full_s2 {N : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 κ terms u) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    κ * (N : ℝ) * (∑ i : Fin N, r i) ≤
      ∑ i : Fin N, ∑ j : Fin N, radialKernel 2 (r i) (r j) :=
  (discrete_bounds hc phi2 psi2 r (fun i => r i) _ (fun i j =>
    pointwise_cosine_sos_s2 hκ1 hH (r i) (r j) (hr i) (hr j)) (fun i w => diag2 w (r i) (hr i))).1

theorem discrete_sum_offdiag_s2 {N : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 κ terms u) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (κ * ((N : ℝ) - 1) - (terms.map Prod.fst).sum) * (∑ i : Fin N, r i) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, radialKernel 2 (r i) (r j) :=
  (discrete_bounds hc phi2 psi2 r (fun i => r i) _ (fun i j =>
    pointwise_cosine_sos_s2 hκ1 hH (r i) (r j) (hr i) (hr j)) (fun i w => diag2 w (r i) (hr i))).2

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

def RadialDomain (s : Nat) (μ : Measure Vec3) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : Vec3 => ‖x‖ ^ (s - 1)) μ ∧
    0 < ∫ x : Vec3, ‖x‖ ^ (s - 1) ∂μ

noncomputable def radialQuotient (s : Nat) (μ : Measure Vec3) : ℝ :=
  (∫ x : Vec3, ∫ y : Vec3, radialKernel s ‖x‖ ‖y‖ ∂μ ∂μ) /
    (∫ x : Vec3, ‖x‖ ^ (s - 1) ∂μ)

noncomputable def betaRad (s : Nat) : ℝ :=
  sInf {q : ℝ | ∃ μ : Measure Vec3, RadialDomain s μ ∧ q = radialQuotient s μ}

private lemma kernel_nonneg (s : ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ radialKernel s r t := by unfold radialKernel; positivity

private lemma unit_quotient (s : ℕ) :
    ∃ μ : Measure Vec3, RadialDomain s μ ∧ 1 = radialQuotient s μ := by
  let e : Vec3 := PiLp.single 2 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨Measure.dirac e, ⟨inferInstance, integrable_dirac (by simp), ?_⟩, ?_⟩
  · simp [integral_dirac, he]
  · norm_num [radialQuotient, integral_dirac, he, radialKernel]

theorem betaRad_le_one (s : Nat) : betaRad s ≤ 1 := by
  unfold betaRad
  apply csInf_le ?_
  · exact unit_quotient s
  refine ⟨0, ?_⟩
  rintro q ⟨μ, hμ, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ =>
    kernel_nonneg _ (norm_nonneg _) (norm_nonneg _)) hμ.2.2.le

private lemma kernel_le_moment (n : ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    radialKernel (n + 1) r t ≤ (r^n + t^n) / 2 := by
  have hm : 0 ≤ max r t := hr.trans (le_max_left _ _)
  unfold radialKernel
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simp
    positivity
  · apply (div_le_iff₀ (mul_pos (by norm_num) h)).2
    rw [pow_succ, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left r t) (pow_nonneg hr n),
      mul_le_mul_of_nonneg_left (le_max_right r t) (pow_nonneg ht n)]

private lemma feature_integrable {μ : Measure Vec3} [IsProbabilityMeasure μ] {n : ℕ}
    (hm : Integrable (fun x : Vec3 => ‖x‖ ^ n) μ) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ r, 0 ≤ r → f r ^ 2 ≤ r^n) : Integrable (fun x : Vec3 => f ‖x‖) μ := by
  apply ((integrable_const (1 : ℝ)).add hm).mono' (hf.comp measurable_norm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change |f ‖x‖| ≤ 1 + ‖x‖ ^ n
  nlinarith [sq_nonneg (|f ‖x‖| - 1), sq_abs (f ‖x‖), hbound ‖x‖ (norm_nonneg x),
    pow_nonneg (norm_nonneg x) n]

private lemma integral_featureSum {μ : Measure Vec3} [IsProbabilityMeasure μ]
    {terms : List (ℝ × ℝ)} (hc : ∀ cw ∈ terms, 0 ≤ cw.1) (f g : ℝ → ℝ → ℝ)
    (hf : ∀ w, Integrable (fun x : Vec3 => f w ‖x‖) μ)
    (hg : ∀ w, Integrable (fun x : Vec3 => g w ‖x‖) μ) :
    Integrable (fun z : Vec3 × Vec3 => featureSum terms f g ‖z.1‖ ‖z.2‖) (μ.prod μ) ∧
    0 ≤ ∫ z : Vec3 × Vec3, featureSum terms f g ‖z.1‖ ‖z.2‖ ∂μ.prod μ := by
  induction terms with
  | nil => simp [featureSum]
  | cons cw tail ih =>
    obtain ⟨hi, hn⟩ := ih (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    let F (x : Vec3) := f cw.2 ‖x‖
    let G (x : Vec3) := g cw.2 ‖x‖
    have hF := (hf cw.2).mul_prod (hf cw.2)
    have hG := (hg cw.2).mul_prod (hg cw.2)
    let P (z : Vec3 × Vec3) := F z.1 * F z.2 + G z.1 * G z.2
    have hP : Integrable P (μ.prod μ) := hF.add hG
    have hsum (z : Vec3 × Vec3) : featureSum (cw :: tail) f g ‖z.1‖ ‖z.2‖ =
        cw.1 * P z + featureSum tail f g ‖z.1‖ ‖z.2‖ := rfl
    simp only [hsum]
    refine ⟨(hP.const_mul cw.1).add hi, ?_⟩
    rw [integral_add (hP.const_mul cw.1) hi, integral_const_mul]
    apply add_nonneg _ hn
    apply mul_nonneg (hc cw (by simp))
    unfold P
    rw [integral_add hF hG, integral_prod_mul F F, integral_prod_mul G G]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma beta_lower {n : ℕ} {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hc : ∀ cw ∈ terms, 0 ≤ cw.1) (f g : ℝ → ℝ → ℝ)
    (hf : ∀ w, Measurable (f w)) (hg : ∀ w, Measurable (g w))
    (hdiag : ∀ w r, 0 ≤ r → f w r ^ 2 + g w r ^ 2 = r ^ n)
    (hpt : ∀ r t, 0 ≤ r → 0 ≤ t → featureSum terms f g r t ≤
      radialKernel (n+1) r t - κ * (r^n + t^n) / 2) :
    κ ≤ betaRad (n+1) := by
  apply le_csInf ⟨1, unit_quotient _⟩
  rintro q ⟨μ, hμ, rfl⟩
  obtain ⟨hprob, hm, hmpos⟩ := hμ
  simp only [Nat.add_sub_cancel] at hm hmpos
  let M (x : Vec3) := ‖x‖ ^ n
  let T (z : Vec3 × Vec3) := M z.1 + M z.2
  let K (z : Vec3 × Vec3) := radialKernel (n+1) ‖z.1‖ ‖z.2‖
  have hT : Integrable T (μ.prod μ) := (hm.comp_fst μ).add (hm.comp_snd μ)
  have hK : Integrable K (μ.prod μ) := by
    apply (hT.div_const 2).mono' (f := K)
    · apply Measurable.aestronglyMeasurable
      dsimp [K, radialKernel]
      fun_prop
    · apply Filter.Eventually.of_forall
      intro z
      change |radialKernel (n+1) ‖z.1‖ ‖z.2‖| ≤ _
      rw [abs_of_nonneg (kernel_nonneg _ (norm_nonneg _) (norm_nonneg _))]
      exact kernel_le_moment n (norm_nonneg _) (norm_nonneg _)
  have hF w := feature_integrable hm (hf w) (fun r hr => by
    linarith only [hdiag w r hr, sq_nonneg (g w r)])
  have hG w := feature_integrable hm (hg w) (fun r hr => by
    linarith only [hdiag w r hr, sq_nonneg (f w r)])
  obtain ⟨hi, hn⟩ := integral_featureSum hc f g hF hG
  have hle := integral_mono (hi.add (hT.const_mul (κ/2))) hK (fun z => by
    change featureSum terms f g ‖z.1‖ ‖z.2‖ + (κ/2) * (M z.1 + M z.2) ≤ K z
    dsimp [K, M]
    linarith only [hpt ‖z.1‖ ‖z.2‖ (norm_nonneg _) (norm_nonneg _)])
  have hmass : (∫ z, T z ∂μ.prod μ) = 2 * ∫ x, M x ∂μ := by
    unfold T
    rw [integral_add (hm.comp_fst μ) (hm.comp_snd μ),
      integral_prod _ (hm.comp_fst μ), integral_prod _ (hm.comp_snd μ)]
    simp [two_mul, M]
  simp only [Pi.add_apply] at hle
  rw [integral_add hi (hT.const_mul (κ/2)), integral_const_mul, hmass] at hle
  unfold radialQuotient
  simp only [Nat.add_sub_cancel]
  apply (le_div_iff₀ hmpos).2
  change κ * (∫ x, M x ∂μ) ≤ ∫ x, ∫ y, K (x,y) ∂μ ∂μ
  rw [← integral_prod _ hK]
  linarith only [hle, hn]

theorem betaRad_ge_of_cert_s3 {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 κ terms u) : κ ≤ betaRad 3 := by
  apply beta_lower (n := 2) hc phi3 psi3 _ _ diag3 (pointwise_cosine_sos_s3 hκ1 hH)
  · intro w
    unfold phi3
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · intro w
    unfold psi3
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem betaRad_ge_of_cert_s2 {κ : ℝ} {terms : List (ℝ × ℝ)}
    (hκ1 : κ ≤ 1) (hc : ∀ cw ∈ terms, 0 ≤ cw.1)
    (hH : ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 κ terms u) : κ ≤ betaRad 2 := by
  apply beta_lower (n := 1) hc phi2 psi2 _ _ (by simpa using diag2)
    (by simpa [featureSum] using pointwise_cosine_sos_s2 hκ1 hH)
  · intro w
    unfold phi2
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · intro w
    unfold psi2
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

end Conjectures.UniversalIonization.CosineSOSCore
