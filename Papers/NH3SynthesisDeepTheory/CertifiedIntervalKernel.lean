import Papers.NH3SynthesisDeepTheory.Common

/-! Rational enclosures, preconditioned fixed points and recursive joint exclusion. -/

namespace Papers.NH3SynthesisDeepTheory

open Set
open scoped NNReal

namespace RatInterval

def add (A B : RatInterval) : RatInterval :=
  ⟨A.lo + B.lo, A.hi + B.hi, add_le_add A.valid B.valid⟩

def sub (A B : RatInterval) : RatInterval :=
  ⟨A.lo - B.hi, A.hi - B.lo, sub_le_sub A.valid B.valid⟩

def mul (A B : RatInterval) : RatInterval :=
  ⟨min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)),
   max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)),
   (min_le_left _ _).trans ((min_le_left _ _).trans
     ((le_max_left _ _).trans (le_max_left _ _)))⟩

def inv (A : RatInterval) (h : 0 < A.lo ∨ A.hi < 0) : RatInterval :=
  ⟨A.hi⁻¹, A.lo⁻¹, h.elim (fun hp => inv_anti₀ hp A.valid)
    (fun hn => (inv_le_inv_of_neg hn (A.valid.trans_lt hn)).2 A.valid)⟩

/-- For even powers, the distance to zero gives the lower endpoint. This also
handles exponent zero without branching on whether the interval contains zero. -/
def pow (A : RatInterval) (n : ℕ) : RatInterval :=
  if h : Even n then
    ⟨(max 0 (max A.lo (-A.hi))) ^ n, (max |A.lo| |A.hi|) ^ n, by
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le ((abs_nonneg _).trans (le_max_left _ _))
        (max_le ((le_abs_self _).trans (le_max_left _ _))
          ((neg_le_abs _).trans (le_max_right _ _)))⟩
  else
    ⟨A.lo ^ n, A.hi ^ n, (Nat.not_even_iff_odd.mp h).strictMono_pow.monotone A.valid⟩

def taylorSum (z : ℚ) (N : ℕ) : ℚ :=
  ∑ m ∈ Finset.range N, z ^ m / (m.factorial : ℚ)

def taylorError (z : ℚ) (N : ℕ) : ℚ :=
  |z| ^ N * ((N.succ : ℚ) / ((N.factorial : ℚ) * N))

def taylor (z : ℚ) (N : ℕ) : RatInterval :=
  ⟨taylorSum z N - taylorError z N, taylorSum z N + taylorError z N, by
    have : 0 ≤ taylorError z N := by unfold taylorError; positivity
    exact (sub_le_self _ this).trans (le_add_of_nonneg_right this)⟩

end RatInterval

namespace CertifiedIntervalKernel

theorem ratInterval_add_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.add B) (x + y) := by
  simpa only [InInterval, RatInterval.add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem ratInterval_sub_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.sub B) (x - y) := by
  simpa only [InInterval, RatInterval.sub, Rat.cast_sub] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

private theorem mul_range {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with h | h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right ha h),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hb h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hb h),
      le_max_of_le_left (mul_le_mul_of_nonpos_right ha h)⟩

theorem ratInterval_mul_sound {A B : RatInterval} {x y : ℝ}
    (hx : InInterval A x) (hy : InInterval B y) : InInterval (A.mul B) (x * y) := by
  have h := mul_range hx.1 hx.2 y
  have left := mul_range hy.1 hy.2 (A.lo : ℝ)
  have right := mul_range hy.1 hy.2 (A.hi : ℝ)
  simp only [mul_comm _ (A.lo : ℝ)] at left
  simp only [mul_comm _ (A.hi : ℝ)] at right
  simp only [InInterval, RatInterval.mul, Rat.cast_min, Rat.cast_mul, Rat.cast_max]
  exact ⟨(min_le_min left.1 right.1).trans h.1, h.2.trans (max_le_max left.2 right.2)⟩

theorem ratInterval_inv_sound {A : RatInterval} {x : ℝ}
    (h : 0 < A.lo ∨ A.hi < 0) (hx : InInterval A x) : InInterval (A.inv h) x⁻¹ := by
  simp only [InInterval, RatInterval.inv, Rat.cast_inv]
  rcases h with hp | hn
  · have hl : (0 : ℝ) < A.lo := by exact_mod_cast hp
    exact ⟨inv_anti₀ (hl.trans_le hx.1) hx.2, inv_anti₀ hl hx.1⟩
  · have hu : (A.hi : ℝ) < 0 := by exact_mod_cast hn
    have hneg := hx.2.trans_lt hu
    exact ⟨(inv_le_inv_of_neg hu hneg).2 hx.2,
      (inv_le_inv_of_neg hneg (hx.1.trans_lt hneg)).2 hx.1⟩

theorem ratInterval_pow_sound {A : RatInterval} {x : ℝ}
    (hx : InInterval A x) (n : ℕ) : InInterval (A.pow n) (x ^ n) := by
  unfold RatInterval.pow
  split
  next he =>
    simp only [InInterval, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, Rat.cast_abs]
    rw [← he.pow_abs x]
    constructor
    · apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self x))
        ((neg_le_neg hx.2).trans (neg_le_abs x)))
    · apply pow_le_pow_left₀ (abs_nonneg _)
      exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg hx.1).trans
        ((neg_le_abs _).trans (le_max_left _ _))), hx.2.trans
          ((le_abs_self _).trans (le_max_right _ _))⟩
  next ho =>
    simp only [InInterval, Rat.cast_pow]
    have hm : Monotone (fun t : ℝ => t ^ n) := (Nat.not_even_iff_odd.mp ho).strictMono_pow.monotone
    exact ⟨hm hx.1, hm hx.2⟩

private theorem exp_small {z : ℚ} {N : ℕ} (hz : |z| ≤ 1) (hn : 0 < N) :
    InInterval (RatInterval.taylor z N) (Real.exp z) := by
  have hr : |(z : ℝ)| ≤ 1 := by exact_mod_cast hz
  have h : |Real.exp z - (RatInterval.taylorSum z N : ℝ)| ≤
      (RatInterval.taylorError z N : ℝ) := by
    unfold RatInterval.taylorSum RatInterval.taylorError
    push_cast
    simpa using Real.exp_bound hr hn
  simp only [InInterval, RatInterval.taylor, Rat.cast_sub, Rat.cast_add]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

/-- Dyadic reduction works for every depth, including the small certificate depths 0 to 4. -/
theorem rat_exp_taylor_enclosure_sound (x : ℚ) (N k : ℕ)
    (hn : 0 < N) (hx : |x / dyadicScale k| ≤ 1) :
    InInterval ((RatInterval.taylor (x / dyadicScale k) N).pow (2 ^ k)) (Real.exp x) := by
  have h := ratInterval_pow_sound (exp_small hx hn) (2 ^ k)
  rw [← Real.exp_nat_mul] at h
  have hs : ((2 ^ k : ℕ) : ℝ) * ((x / dyadicScale k : ℚ) : ℝ) = x := by
    have hp : (dyadicScale k : ℝ) ≠ 0 := by exact_mod_cast (dyadicScale_pos k).ne'
    rw [Rat.cast_div, show ((2 ^ k : ℕ) : ℝ) = (dyadicScale k : ℝ) by
      simp [dyadicScale], mul_div_cancel₀ _ hp]
  rwa [hs] at h

/-! ## Binary covers and observation bands -/

/-- The leaf implication is local to a box. No external assertion that the
collection of leaf boxes covers the root is required. -/
theorem certTree_binary_split_cover_sound {n k : ℕ}
    (tree : CertTree n k) (B : RatBox n)
    (check : RatBox n → Fin k → RatInterval → Prop) (excluded : (Fin n → ℝ) → Prop)
    (valid : tree.Valid check B)
    (leaf : ∀ b j I, check b j I → ∀ x, InBox b x → excluded x) :
    ∀ x, InBox B x → excluded x := by
  induction tree generalizing B with
  | leaf j I => exact leaf B j I valid
  | split i c l r ihl ihr =>
    obtain ⟨hl, hr, vl, vr⟩ := valid
    intro x hx
    rcases le_total (x i) (c : ℝ) with h | h
    · apply ihl _ vl x
      intro d
      by_cases hd : d = i
      · subst d
        rw [CertTree.lower, Function.update_self]
        exact ⟨(hx i).1, h⟩
      · rw [CertTree.lower, Function.update_of_ne hd]
        exact hx d
    · apply ihr _ vr x
      intro d
      by_cases hd : d = i
      · subst d
        rw [CertTree.upper, Function.update_self]
        exact ⟨h, (hx i).2⟩
      · rw [CertTree.upper, Function.update_of_ne hd]
        exact hx d

def expandedBand (obs : RatInterval) (δ : ℚ) (hδ : 0 ≤ δ) : RatInterval :=
  ⟨obs.lo - δ, obs.hi + δ,
    (sub_le_self _ hδ).trans (obs.valid.trans (le_add_of_nonneg_right hδ))⟩

def separated (I J : RatInterval) : Bool := ratLT I.hi J.lo || ratLT J.hi I.lo

def leafExcludes {n k : ℕ} (model : (Fin n → ℝ) → Fin k → ℝ) (band : Fin k → RatInterval)
    (b : RatBox n) (j : Fin k) (I : RatInterval) : Prop :=
  (∀ x, InBox b x → InInterval I (model x j)) ∧ separated I (band j) = true

theorem joint_multi_observable_certTree_falsification {n k : ℕ}
    (tree : CertTree n k) (B : RatBox n) (model : (Fin n → ℝ) → Fin k → ℝ)
    (obs : Fin k → RatInterval) (δ : Fin k → ℚ) (hδ : ∀ j, 0 ≤ δ j)
    (valid : tree.Valid (leafExcludes model (fun j => expandedBand (obs j) (δ j) (hδ j))) B) :
    ¬ ∃ x, InBox B x ∧ ∀ j, InInterval (expandedBand (obs j) (δ j) (hδ j)) (model x j) := by
  let band := fun j => expandedBand (obs j) (δ j) (hδ j)
  rintro ⟨x, hx, hfit⟩
  refine certTree_binary_split_cover_sound tree B (leafExcludes model band)
    (fun y => ¬ ∀ j, InInterval (band j) (model y j)) valid ?_ x hx hfit
  rintro b j I ⟨enclosed, disj⟩ y hy fit
  have hI := enclosed y hy
  have hJ := fit j
  rw [separated, Bool.or_eq_true, ratLT_iff, ratLT_iff] at disj
  rcases disj with h | h
  · exact (not_lt_of_ge (hJ.1.trans hI.2)) (by exact_mod_cast h)
  · exact (not_lt_of_ge (hI.1.trans hJ.2)) (by exact_mod_cast h)

/-! ## Contractions of preconditioned residual maps -/

private theorem fixed_on_box {E : Type*} [MetricSpace E] [CompleteSpace E]
    {g : E → E} {s : Set E} {q : ℝ≥0} (hq : q < 1) (closed : IsClosed s)
    (nonempty : s.Nonempty) (selfMap : MapsTo g s s) (lip : LipschitzOnWith q g s) :
    ∃! x, x ∈ s ∧ g x = x := by
  obtain ⟨x, hx⟩ := nonempty
  have hc : ContractingWith q (selfMap.restrict g s s) :=
    ⟨hq, fun a b => lip a.property b.property⟩
  obtain ⟨u, hu, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' closed.isComplete selfMap hc hx (edist_ne_top _ _)
  refine ⟨u, ⟨hu, hfix⟩, ?_⟩
  rintro v ⟨hv, hvfix⟩
  exact congrArg Subtype.val (hc.fixedPoint_unique' (x := ⟨v, hv⟩) (y := ⟨u, hu⟩)
    (Subtype.ext hvfix) (Subtype.ext hfix))

/-- In one dimension Y is a nonzero inverse-slope approximation. The derivative
bound and self-inclusion are required only on the proposed root interval. -/
theorem krawczyk_1d_root_exists_unique (f f' : ℝ → ℝ) (a b Y : ℝ) (q : ℝ≥0)
    (hab : a < b) (hY : Y ≠ 0) (hq : q < 1)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (selfMap : MapsTo (fun x => x - Y * f x) (Icc a b) (Icc a b))
    (bound : ∀ x ∈ Icc a b, |1 - Y * f' x| ≤ q) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  have lip : LipschitzOnWith q (fun x => x - Y * f x) (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x => 1 - Y * f' x)
    · exact fun x hx => (hasDerivWithinAt_id x _).sub ((hd x hx).const_mul Y)
    · intro x hx
      change ‖1 - Y * f' x‖ ≤ (q : ℝ)
      simpa only [Real.norm_eq_abs] using bound x hx
  simpa [sub_eq_self, hY] using
    fixed_on_box hq isClosed_Icc ⟨a, left_mem_Icc.mpr hab.le⟩ selfMap lip

noncomputable section

abbrev Vec2 := Fin 2 → ℝ
abbrev End2 := Vec2 →L[ℝ] Vec2

def diagonal (D : Vec2) : End2 :=
  ContinuousLinearMap.pi fun i => D i • ContinuousLinearMap.proj i

def physical (m D u : Vec2) : Vec2 := m + diagonal D u

def normalized (m D x : Vec2) : Vec2 := diagonal D⁻¹ (x - m)

def box2 (m D : Vec2) : Set Vec2 := {x | ∀ i, |x i - m i| ≤ D i}

def unitBox : Set Vec2 := Metric.closedBall (0 : Vec2) 1

def rowBound (M : End2) (D : Vec2) (i : Fin 2) : ℝ :=
  ∑ j, |LinearMap.toMatrix' M.toLinearMap i j| * D j / D i

def rhoD (M : End2) (D : Vec2) : ℝ := max (rowBound M D 0) (rowBound M D 1)

private theorem normalized_physical (m D u : Vec2) (hD : ∀ i, 0 < D i) :
    normalized m D (physical m D u) = u := by
  ext i
  simp [normalized, physical, diagonal, (hD i).ne']

private theorem physical_normalized (m D x : Vec2) (hD : ∀ i, 0 < D i) :
    physical m D (normalized m D x) = x := by
  ext i
  simp [normalized, physical, diagonal, (hD i).ne']

theorem mem_box2_iff (m D x : Vec2) (hD : ∀ i, 0 < D i) :
    x ∈ box2 m D ↔ normalized m D x ∈ unitBox := by
  rw [unitBox, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  change (∀ i, |x i - m i| ≤ D i) ↔ _
  apply forall_congr'
  intro i
  simp only [normalized, diagonal, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.inv_apply, Pi.sub_apply, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_pos (hD i), inv_mul_le_iff₀ (hD i), mul_one]

/-- The row test is on the physical derivative M. Conjugation by the diagonal
half-width matrix turns this weighted bound into the ordinary sup norm bound. -/
private theorem normalized_norm_le (D : Vec2) (hD : ∀ i, 0 < D i) (M : End2)
    (q : ℝ≥0) (h : rhoD M D ≤ q) :
    ‖(diagonal D⁻¹).comp (M.comp (diagonal D))‖ ≤ (q : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ q.coe_nonneg
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg q.coe_nonneg (norm_nonneg v))).2
  intro i
  have hi : rowBound M D i ≤ q := by
    rcases max_le_iff.mp h with ⟨h₀, h₁⟩
    fin_cases i
    · exact h₀
    · exact h₁
  let A := LinearMap.toMatrix' M.toLinearMap
  have hm : M (diagonal D v) i = ∑ j, A i j * (D j * v j) := by
    have eq : M (diagonal D v) = A.mulVec (diagonal D v) :=
      (LinearMap.toMatrix'_mulVec M.toLinearMap _).symm
    rw [eq]
    rfl
  change ‖(D i)⁻¹ * M (diagonal D v) i‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hD i), hm, ← div_eq_inv_mul]
  calc
    _ ≤ (∑ j, |A i j * (D j * v j)|) / D i :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hD i).le
    _ ≤ rowBound M D i * ‖v‖ := by
      rw [Finset.sum_div, rowBound, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_pos (hD j), ← mul_assoc, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (hD i).le
      exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j)
        (mul_nonneg (abs_nonneg _) (hD j).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)

/-- A self-mapping preconditioned step with a weighted row bound below one
has exactly one residual zero in the original physical box. -/
theorem krawczyk_2d_normalized_contraction_sound (f : Vec2 → Vec2) (J : Vec2 → End2)
    (m D : Vec2) (Y : End2) (q : ℝ≥0) (hD : ∀ i, 0 < D i)
    (hY : Function.Injective Y) (hq : q < 1)
    (hd : ∀ x ∈ box2 m D, HasFDerivAt f (J x) x)
    (selfMap : MapsTo (fun x => x - Y (f x)) (box2 m D) (box2 m D))
    (bound : ∀ x ∈ box2 m D, rhoD (ContinuousLinearMap.id ℝ Vec2 - Y.comp (J x)) D ≤ q) :
    ∃! x, x ∈ box2 m D ∧ f x = 0 := by
  let step := fun x => x - Y (f x)
  let g := fun u => normalized m D (step (physical m D u))
  let M := fun x => ContinuousLinearMap.id ℝ Vec2 - Y.comp (J x)
  let dg := fun u => (diagonal D⁻¹).comp ((M (physical m D u)).comp (diagonal D))
  have into (u : Vec2) (hu : u ∈ unitBox) : physical m D u ∈ box2 m D :=
    (mem_box2_iff _ _ _ hD).mpr (by rwa [normalized_physical _ _ _ hD])
  have maps : MapsTo g unitBox unitBox := fun u hu =>
    (mem_box2_iff _ _ _ hD).mp (selfMap (into u hu))
  have derivG (u : Vec2) (hu : u ∈ unitBox) : HasFDerivWithinAt g (dg u) unitBox u := by
    have hx : HasFDerivAt (physical m D) (diagonal D) u :=
      (diagonal D).hasFDerivAt.const_add m
    have hs : HasFDerivAt step (M (physical m D u)) (physical m D u) :=
      (hasFDerivAt_id _).sub (Y.hasFDerivAt.comp _ (hd _ (into u hu)))
    exact ((diagonal D⁻¹).hasFDerivAt.comp u ((hs.comp u hx).sub_const m)).hasFDerivWithinAt
  have boundG (u : Vec2) (hu : u ∈ unitBox) : ‖dg u‖ ≤ (q : ℝ) :=
    normalized_norm_le D hD _ q (bound _ (into u hu))
  have lip : LipschitzOnWith q g unitBox := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0 : Vec2) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      derivG boundG hv hu
  have h0 : (0 : Vec2) ∈ unitBox := Metric.mem_closedBall_self zero_le_one
  obtain ⟨u, ⟨hu, hfix⟩, unique⟩ :=
    fixed_on_box hq Metric.isClosed_closedBall ⟨0, h0⟩ maps lip
  refine ⟨physical m D u, ⟨into u hu, ?_⟩, ?_⟩
  · have eq := congrArg (physical m D) hfix
    dsimp only [g, step] at eq
    rw [physical_normalized _ _ _ hD, sub_eq_self] at eq
    exact hY (eq.trans (map_zero Y).symm)
  · rintro x ⟨hx, hz⟩
    have heq : g (normalized m D x) = normalized m D x := by
      simp [g, step, physical_normalized _ _ _ hD, hz]
    have h := unique _ ⟨(mem_box2_iff _ _ _ hD).mp hx, heq⟩
    rw [← h, physical_normalized _ _ _ hD]

end
end CertifiedIntervalKernel
end Papers.NH3SynthesisDeepTheory
