import Papers.NH3SynthesisMechanisms.Common

/-!
# Vacancy orders and branch identification in lattice nitrogen replenishment

## ModelAssumptions

The steady rate uses positive nitrogen, hydrogen and ammonia pressures `n`, `p`, `a`.
The kinetic and vacancy equilibrium constants are positive and independent of pressure.
A common metal surface factor depends only on hydrogen and ammonia. It is positive
and has both partial derivatives at each operating point under consideration.
The powers of the hydrogen square root and of the vacancy fraction are natural numbers.
Positive vacancy orders include single-vacancy and double-vacancy refill.

In the pre-reduced transient the vacancy fraction is fixed independently of pressure.
The measured exchange rate includes a constant probability of recombinative escape.
-/

namespace Papers.NH3SynthesisMechanisms.MvKDegeneracy

open ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
open Filter Set
open scoped Topology

noncomputable section

/-- Local assumptions on the shared metal surface factor. -/
structure RegularAt (ψ : ℝ → ℝ → ℝ) (p a : ℝ) : Prop where
  pos : 0 < ψ p a
  hydrogen : DifferentiableAt ℝ (fun q => ψ q a) p
  ammonia : DifferentiableAt ℝ (ψ p) a

def bPsi (ψ : ℝ → ℝ → ℝ) (p a : ℝ) : ℝ := reactionOrder (fun q => ψ q a) p

def gPsi (ψ : ℝ → ℝ → ℝ) (p a : ℝ) : ℝ := reactionOrder (ψ p) a

/-- Vacancy odds are K times the hydrogen pressure to the power 3/2 divided by ammonia pressure. -/
def vacancy (K p a : ℝ) : ℝ := coverage K (√p ^ 3 / a)

def rate (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ) (n p a : ℝ) : ℝ :=
  k * n * √p ^ m * vacancy K p a ^ ν * ψ p a

def alpha (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ) (n p a : ℝ) : ℝ :=
  reactionOrder (fun q => rate m ν k K ψ q p a) n

def beta (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ) (n p a : ℝ) : ℝ :=
  reactionOrder (fun q => rate m ν k K ψ n q a) p

def gamma (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ) (n p a : ℝ) : ℝ :=
  reactionOrder (fun q => rate m ν k K ψ n p q) a

/-! ### Logarithmic differentiation of the rate factors -/

private structure HasElasticity (f : ℝ → ℝ) (p z : ℝ) : Prop where
  pos : 0 < f p
  diff : HasDerivAt f (f p * z / p) p

namespace HasElasticity

variable {p x y : ℝ} {f g : ℝ → ℝ}

private theorem order (hf : HasElasticity f p x) (hp : 0 < p) :
    reactionOrder f p = x := by
  rw [reactionOrder_of_hasDerivAt hf.pos hf.diff]
  field_simp [hf.pos.ne']

private theorem of_diff (hp : 0 < p) (hf : 0 < f p) (hd : DifferentiableAt ℝ f p) :
    HasElasticity f p (reactionOrder f p) := by
  refine ⟨hf, ?_⟩
  rw [reactionOrder_of_hasDerivAt hf hd.hasDerivAt]
  convert hd.hasDerivAt using 1
  field_simp

private theorem const (hx : 0 < x) : HasElasticity (fun _ => x) p 0 := by
  refine ⟨hx, ?_⟩
  simpa using hasDerivAt_const p x

private theorem pressure (hp : 0 < p) : HasElasticity (fun q => q) p 1 := by
  refine ⟨hp, ?_⟩
  simpa [hp.ne'] using hasDerivAt_id' p

private theorem sqrt (hp : 0 < p) : HasElasticity Real.sqrt p (1 / 2) := by
  refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
  convert Real.hasDerivAt_sqrt hp.ne' using 1
  field_simp
  exact Real.sq_sqrt hp.le

private theorem mul (hf : HasElasticity f p x) (hg : HasElasticity g p y) :
    HasElasticity (fun q => f q * g q) p (x + y) := by
  refine ⟨mul_pos hf.pos hg.pos, ?_⟩
  convert hf.diff.fun_mul hg.diff using 1
  ring

private theorem div (hf : HasElasticity f p x) (hg : HasElasticity g p y) :
    HasElasticity (fun q => f q / g q) p (x - y) := by
  refine ⟨div_pos hf.pos hg.pos, ?_⟩
  convert hf.diff.fun_div hg.diff hg.pos.ne' using 1
  field_simp [hg.pos.ne']

private theorem pow (hf : HasElasticity f p x) (m : ℕ) :
    HasElasticity (fun q => f q ^ m) p (m * x) := by
  induction m with
  | zero => simpa using (const (p := p) one_pos)
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul hf

private theorem isotherm (hf : HasElasticity f p x) {K : ℝ} (hK : 0 < K) :
    HasElasticity (fun q => coverage K (f q)) p (x * (1 - coverage K (f p))) := by
  have hn := (const hK).mul hf
  rw [zero_add] at hn
  have hd : HasElasticity (fun q => 1 + K * f q) p (coverage K (f p) * x) := by
    have h := add_pos one_pos hn.pos
    refine ⟨h, ?_⟩
    convert hn.diff.const_add 1 using 1
    rw [coverage, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [mul_sub, mul_one, mul_comm x (coverage K (f p))]
  exact hn.div hd

end HasElasticity

/-- All three pressure orders of the full rate, with strict bounds on the vacancy
contributions. For order two these intervals are (0, 3) and (-2, 0). -/
theorem mvk_vacancy_equilibrium_orders (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ)
    (n p a : ℝ) (hν : 0 < ν) (hk : 0 < k) (hK : 0 < K)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hψ : RegularAt ψ p a) :
    vacancy K p a ∈ Ioo (0 : ℝ) 1 ∧
    alpha m ν k K ψ n p a = 1 ∧
    beta m ν k K ψ n p a = m / 2 + 3 * ν / 2 * (1 - vacancy K p a) + bPsi ψ p a ∧
    gamma m ν k K ψ n p a = -(ν : ℝ) * (1 - vacancy K p a) + gPsi ψ p a ∧
    beta m ν k K ψ n p a - m / 2 - bPsi ψ p a ∈ Ioo (0 : ℝ) (3 * ν / 2) ∧
    gamma m ν k K ψ n p a - gPsi ψ p a ∈ Ioo (-(ν : ℝ)) 0 := by
  have hs := Real.sqrt_pos.mpr hp
  have hq := div_pos (pow_pos hs 3) ha
  have hv : vacancy K p a ∈ Ioo (0 : ℝ) 1 :=
    ⟨coverage_pos hK hq, coverage_lt_one hK hq⟩
  have hα : alpha m ν k K ψ n p a = 1 := by
    have h := (HasElasticity.const hk).mul (HasElasticity.pressure hn)
    have hm := h.mul (HasElasticity.const (pow_pos hs m))
    have hvν := hm.mul (HasElasticity.const (pow_pos hv.1 ν))
    simpa only [alpha, rate, zero_add, add_zero] using
      (hvν.mul (HasElasticity.const hψ.pos)).order hn
  have hβ : beta m ν k K ψ n p a =
      m / 2 + 3 * ν / 2 * (1 - vacancy K p a) + bPsi ψ p a := by
    have h := HasElasticity.sqrt hp
    have hvν := (((h.pow 3).div (HasElasticity.const ha)).isotherm hK).pow ν
    have hm := (HasElasticity.const (mul_pos hk hn)).mul (h.pow m)
    have hf := HasElasticity.of_diff hp hψ.pos hψ.hydrogen
    apply ((hm.mul hvν).mul hf).order hp |>.trans
    unfold vacancy bPsi
    push_cast
    ring
  have hγ : gamma m ν k K ψ n p a = -(ν : ℝ) * (1 - vacancy K p a) + gPsi ψ p a := by
    have h := (HasElasticity.const (pow_pos hs 3)).div (HasElasticity.pressure ha)
    have hvν := (h.isotherm hK).pow ν
    have hm := HasElasticity.const (p := a) (mul_pos (mul_pos hk hn) (pow_pos hs m))
    have hf := HasElasticity.of_diff ha hψ.pos hψ.ammonia
    apply ((hm.mul hvν).mul hf).order ha |>.trans
    unfold vacancy gPsi
    ring
  refine ⟨hv, hα, hβ, hγ, ?_⟩
  rw [hβ, hγ]
  have ht : (0 : ℝ) < ν := by exact_mod_cast hν
  have hlo := mul_pos ht (sub_pos.mpr hv.2)
  have hhi := mul_pos ht hv.1
  constructor <;> constructor <;> linarith only [hlo, hhi]

/-- The same linear combination eliminates the vacancy term at every refill order. -/
theorem mvk_order_elimination_invariant (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ)
    (n p a : ℝ) (hν : 0 < ν) (hk : 0 < k) (hK : 0 < K)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hψ : RegularAt ψ p a) :
    beta m ν k K ψ n p a + 3 / 2 * gamma m ν k K ψ n p a =
      m / 2 + bPsi ψ p a + 3 / 2 * gPsi ψ p a := by
  obtain ⟨_, _, hβ, hγ, _⟩ :=
    mvk_vacancy_equilibrium_orders m ν k K ψ n p a hν hk hK hn hp ha hψ
  rw [hβ, hγ]
  ring

/-! ### Single-condition matching -/

/-- A positive parameter pair fits the target rate, nitrogen order and hydrogen order. -/
def Matches (m ν : ℕ) (k K : ℝ) (ψ : ℝ → ℝ → ℝ) (n p a r₀ β : ℝ) : Prop :=
  0 < k ∧ 0 < K ∧ rate m ν k K ψ n p a = r₀ ∧
  alpha m ν k K ψ n p a = 1 ∧ beta m ν k K ψ n p a = β

private theorem realize_vacancy {p a v : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ K : ℝ, 0 < K ∧ vacancy K p a = v := by
  have hx := div_pos (pow_pos (Real.sqrt_pos.mpr hp) 3) ha
  have hw := sub_pos.mpr hv.2
  have ho := div_pos hv.1 hw
  refine ⟨v / (1 - v) / (√p ^ 3 / a), div_pos ho hx, ?_⟩
  rw [vacancy, coverage, div_mul_cancel₀ _ hx.ne']
  apply (div_eq_iff (add_pos one_pos ho).ne').mpr
  field_simp
  ring

private theorem exists_matches_iff (m ν : ℕ) (ψ : ℝ → ℝ → ℝ) (n p a r₀ β : ℝ)
    (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hr : 0 < r₀)
    (hψ : RegularAt ψ p a) :
    (∃ k K : ℝ, Matches m ν k K ψ n p a r₀ β) ↔
      β - m / 2 - bPsi ψ p a ∈ Ioo (0 : ℝ) (3 * ν / 2) := by
  constructor
  · rintro ⟨k, K, hk, hK, _, _, hβ⟩
    obtain ⟨_, _, _, _, hb, _⟩ :=
      mvk_vacancy_equilibrium_orders m ν k K ψ n p a hν hk hK hn hp ha hψ
    exact hβ ▸ hb
  · intro hb
    have hc : (0 : ℝ) < 3 * ν / 2 := by positivity
    let t := (β - m / 2 - bPsi ψ p a) / (3 * ν / 2)
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hb.1 hc, (div_lt_one hc).mpr hb.2⟩
    have hv : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    obtain ⟨K, hK, hV⟩ := realize_vacancy hp ha hv
    let d := n * √p ^ m * (1 - t) ^ ν * ψ p a
    have hd : 0 < d :=
      mul_pos (mul_pos (mul_pos hn (pow_pos (Real.sqrt_pos.mpr hp) m)) (pow_pos hv.1 ν)) hψ.pos
    let k := r₀ / d
    have hk : 0 < k := div_pos hr hd
    obtain ⟨_, hα, hβ, _⟩ :=
      mvk_vacancy_equilibrium_orders m ν k K ψ n p a hν hk hK hn hp ha hψ
    refine ⟨k, K, hk, hK, ?_, hα, ?_⟩
    · rw [rate, hV]
      calc
        _ = k * d := by unfold d; ring
        _ = r₀ := div_mul_cancel₀ _ hd.ne'
    · rw [hβ, hV, sub_sub_cancel]
      unfold t
      rw [mul_div_cancel₀ _ hc.ne']
      ring

/-- The two branch fits exist exactly in the open overlap of their hydrogen order
ranges. Matching the hydrogen orders alone forces a one-third ammonia order gap.
The last equivalence gives the sharp threshold for disjoint symmetric error intervals. -/
theorem mvk_m0_m1_matched_beta_gamma_gap (ν : ℕ) (ψ : ℝ → ℝ → ℝ) (n p a r₀ β : ℝ)
    (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hr : 0 < r₀)
    (hψ : RegularAt ψ p a) :
    ((∃ k₁ K₁ k₂ K₂ : ℝ, Matches 0 ν k₁ K₁ ψ n p a r₀ β ∧ Matches 1 ν k₂ K₂ ψ n p a r₀ β) ↔
      β - bPsi ψ p a ∈ Ioo (1 / 2 : ℝ) (3 * ν / 2)) ∧
    ∀ k₁ K₁ k₂ K₂ : ℝ, 0 < k₁ → 0 < K₁ → 0 < k₂ → 0 < K₂ →
      beta 0 ν k₁ K₁ ψ n p a = beta 1 ν k₂ K₂ ψ n p a →
      gamma 1 ν k₂ K₂ ψ n p a - gamma 0 ν k₁ K₁ ψ n p a = 1 / 3 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        (gamma 0 ν k₁ K₁ ψ n p a + δ < gamma 1 ν k₂ K₂ ψ n p a - δ ↔ δ < 1 / 6) := by
  constructor
  · have h₁ := exists_matches_iff 0 ν ψ n p a r₀ β hν hn hp ha hr hψ
    have h₂ := exists_matches_iff 1 ν ψ n p a r₀ β hν hn hp ha hr hψ
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero] at h₁ h₂
    constructor
    · rintro ⟨k₁, K₁, k₂, K₂, hfit₁, hfit₂⟩
      have hl := (h₂.mp ⟨k₂, K₂, hfit₂⟩).1
      exact ⟨by linarith only [hl], (h₁.mp ⟨k₁, K₁, hfit₁⟩).2⟩
    · rintro ⟨hl, hu⟩
      obtain ⟨k₁, K₁, hfit₁⟩ := h₁.mpr ⟨by linarith only [hl], hu⟩
      obtain ⟨k₂, K₂, hfit₂⟩ := h₂.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
      exact ⟨k₁, K₁, k₂, K₂, hfit₁, hfit₂⟩
  · intro k₁ K₁ k₂ K₂ hk₁ hK₁ hk₂ hK₂ hb
    have he₁ := mvk_order_elimination_invariant 0 ν k₁ K₁ ψ n p a hν hk₁ hK₁ hn hp ha hψ
    have he₂ := mvk_order_elimination_invariant 1 ν k₂ K₂ ψ n p a hν hk₂ hK₂ hn hp ha hψ
    norm_num only [Nat.cast_zero, Nat.cast_one] at he₁ he₂
    have gap : gamma 1 ν k₂ K₂ ψ n p a - gamma 0 ν k₁ K₁ ψ n p a = 1 / 3 := by
      linarith only [he₁, he₂, hb]
    refine ⟨gap, ?_⟩
    intro δ _
    constructor <;> intro h <;> linarith only [gap, h]

/-- Two direct branches of the same refill order have identical order triples on
the full positive pressure domain exactly when their vacancy constants agree. -/
theorem mvk_m0_shared_kv_identity (ν : ℕ) (k₁ K₁ k₂ K₂ : ℝ) (ψ : ℝ → ℝ → ℝ)
    (hν : 0 < ν) (hk₁ : 0 < k₁) (hK₁ : 0 < K₁) (hk₂ : 0 < k₂) (hK₂ : 0 < K₂)
    (hψ : ∀ p a : ℝ, 0 < p → 0 < a → RegularAt ψ p a) :
    (∀ n p a : ℝ, 0 < n → 0 < p → 0 < a →
      alpha 0 ν k₁ K₁ ψ n p a = alpha 0 ν k₂ K₂ ψ n p a ∧
      beta 0 ν k₁ K₁ ψ n p a = beta 0 ν k₂ K₂ ψ n p a ∧
      gamma 0 ν k₁ K₁ ψ n p a = gamma 0 ν k₂ K₂ ψ n p a) ↔ K₁ = K₂ := by
  constructor
  · intro h
    have hγ := (h 1 1 1 one_pos one_pos one_pos).2.2
    have hreg := hψ 1 1 one_pos one_pos
    obtain ⟨_, _, _, hg₁, _⟩ :=
      mvk_vacancy_equilibrium_orders 0 ν k₁ K₁ ψ 1 1 1 hν hk₁ hK₁ one_pos one_pos one_pos hreg
    obtain ⟨_, _, _, hg₂, _⟩ :=
      mvk_vacancy_equilibrium_orders 0 ν k₂ K₂ ψ 1 1 1 hν hk₂ hK₂ one_pos one_pos one_pos hreg
    rw [hg₁, hg₂] at hγ
    have ht : (0 : ℝ) < ν := by exact_mod_cast hν
    have hv : vacancy K₁ 1 1 = vacancy K₂ 1 1 :=
      sub_right_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (add_right_cancel hγ))
    apply (coverage_strictMonoOn one_pos).injOn hK₁ hK₂
    simpa [vacancy, coverage] using hv
  · rintro rfl n p a hn hp ha
    obtain ⟨_, hα₁, hβ₁, hγ₁, _⟩ :=
      mvk_vacancy_equilibrium_orders 0 ν k₁ K₁ ψ n p a hν hk₁ hK₁ hn hp ha (hψ p a hp ha)
    obtain ⟨_, hα₂, hβ₂, hγ₂, _⟩ :=
      mvk_vacancy_equilibrium_orders 0 ν k₂ K₁ ψ n p a hν hk₂ hK₂ hn hp ha (hψ p a hp ha)
    exact ⟨hα₁.trans hα₂.symm, hβ₁.trans hβ₂.symm, hγ₁.trans hγ₂.symm⟩

/-! ### Pre-reduced transient with pinned vacancies -/

/-- One-way nitrogen cleavage at a fixed initial vacancy fraction φ₀. -/
def pinnedCleavage (m ν : ℕ) (k n φ₀ p : ℝ) : ℝ := k * n * √p ^ m * φ₀ ^ ν

/-- Isotope exchange counted after recombination and escape with probability η. -/
def nier (m ν : ℕ) (k n φ₀ η p : ℝ) : ℝ := η * pinnedCleavage m ν k n φ₀ p

/-- Both channels exchange at positive hydrogen pressure. Only direct splitting
retains a positive right limit as the hydrogen pressure goes to zero. -/
theorem mvk_prereduced_transient_nier_separability (ν : ℕ) (k₁ k₂ n φ₀ η : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hn : 0 < n) (hφ : φ₀ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    (∀ p : ℝ, 0 < p → 0 < nier 0 ν k₁ n φ₀ η p ∧ 0 < nier 1 ν k₂ n φ₀ η p) ∧
    0 < η * k₁ * n * φ₀ ^ ν ∧
    Tendsto (nier 0 ν k₁ n φ₀ η) (𝓝[>] 0) (𝓝 (η * k₁ * n * φ₀ ^ ν)) ∧
    Tendsto (nier 1 ν k₂ n φ₀ η) (𝓝[>] 0) (𝓝 0) := by
  have hv := pow_pos hφ.1 ν
  have he := hη.1
  have hc (m : ℕ) (k : ℝ) : ContinuousAt (nier m ν k n φ₀ η) 0 :=
    continuousAt_const.mul ((continuousAt_const.mul
      ((continuousAt_id' (0 : ℝ)).sqrt.pow m)).mul continuousAt_const)
  refine ⟨?_, by positivity, ?_, ?_⟩
  · intro p hp
    unfold nier pinnedCleavage
    constructor <;> positivity
  · simpa [nier, pinnedCleavage, mul_assoc] using
      (hc 0 k₁).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · simpa [nier, pinnedCleavage] using
      (hc 1 k₂).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

end
end Papers.NH3SynthesisMechanisms.MvKDegeneracy
