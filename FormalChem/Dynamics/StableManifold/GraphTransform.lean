module

public import FormalChem.Dynamics.HartmanGrobman
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The graph transform, its differential and bounded orbits

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open Function Set Filter BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction NNReal

namespace FormalChem.Dynamics.StableManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Constants for the time-one map, in adapted norms. The base can include
center directions. The last bound controls the transform on tangent maps. -/
structure Gap (s u k : ℝ≥0) : Prop where
  normal : u * (1 + 2 * k) < 1
  domination : u * (s + 3 * k) < 1

private abbrev Graph (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
  {p : E →ᵇ F // LipschitzWith 1 p ∧ p 0 = 0}

private instance [CompleteSpace F] : CompleteSpace (Graph E F) := by
  refine @IsClosed.completeSpace_coe (E →ᵇ F) _ _ {p | LipschitzWith 1 p ∧ p 0 = 0} ?_
  exact ((isClosed_setOfPred_lipschitzWith (α := E) (β := F) 1).preimage
    (continuous_pi fun x => continuous_eval_const x)).inter
    (isClosed_eq (continuous_eval_const 0) continuous_const)

private instance : Nonempty (Graph E F) :=
  ⟨⟨0, LipschitzWith.mk_one (fun _ _ => (dist_self (0 : F)).le.trans dist_nonneg), rfl⟩⟩

private def liftGraph (p : E → F) (x : E) := (x, p x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem lift_lip {p : E → F} (hp : LipschitzWith 1 p) :
    LipschitzWith 1 (liftGraph p) :=
  LipschitzWith.mk_one fun x y => max_le le_rfl (by simpa [liftGraph] using hp.dist_le_mul x y)

variable (S : E →L[ℝ] E) (U : F ≃L[ℝ] F) (g : (E × F) →ᵇ (E × F))

/-- Perturbed return map in splitting coordinates. -/
def splitMap (z : E × F) : E × F := (S z.1, U z.2) + g z

private def base (p : E → F) (x : E) := S x + (g (liftGraph p x)).1

variable {s u k : ℝ≥0}

omit [NormedSpace ℝ F] in
private theorem base_lip (hs : ‖S‖ ≤ s) (hg : LipschitzWith k g)
    {p : E → F} (hp : LipschitzWith 1 p) : LipschitzWith (s+k) (base S g p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (S x + _) (S y + _) ≤ _
  rw [NNReal.coe_add, add_mul]
  apply (dist_add_add_le _ _ _ _).trans
  refine add_le_add ((S.dist_le_opNorm _ _).trans (by gcongr)) ?_
  exact (le_max_left _ _).trans ((hg.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (by simpa using (lift_lip hp).dist_le_mul x y) k.val_nonneg))

private def transform (p : E →ᵇ F) : E →ᵇ F :=
  ofNormedAddCommGroup (fun x => U.symm (p (base S g p x) - (g (liftGraph p x)).2))
    (by unfold base liftGraph; fun_prop) (‖U.symm.toContinuousLinearMap‖ * (‖p‖ + ‖g‖))
    (fun x => U.symm.toContinuousLinearMap.le_opNorm_of_le ((norm_sub_le _ _).trans
      (add_le_add (p.norm_coe_le_norm _) ((norm_snd_le _).trans (g.norm_coe_le_norm _)))))

private theorem transform_graph (hs : ‖S‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (hg : LipschitzWith k g) (h0 : g 0 = 0) (gap : Gap s u k) (p : Graph E F) :
    LipschitzWith 1 (transform S U g p.val) ∧ transform S U g p.val 0 = 0 := by
  constructor
  · apply LipschitzWith.mk_one
    intro x y
    have hb := (base_lip S g hs hg p.property.1).dist_le_mul x y
    have hd := (lift_lip p.property.1).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at hd
    have hj := (hg.dist_le_mul (liftGraph p.val x) (liftGraph p.val y)).trans
      (mul_le_mul_of_nonneg_left hd k.val_nonneg)
    have hp := p.property.1.dist_le_mul (base S g p.val x) (base S g p.val y)
    simp only [NNReal.coe_one, one_mul] at hp
    apply (U.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
    apply (mul_le_mul hu ((dist_sub_sub_le _ _ _ _).trans
      (add_le_add (hp.trans hb) ((le_max_right _ _).trans hj))) dist_nonneg u.val_nonneg).trans
    have h : (u : ℝ) * (s + 3 * k) < 1 := by exact_mod_cast gap.domination
    rw [NNReal.coe_add, ← add_mul, ← mul_assoc]
    exact mul_le_of_le_one_left dist_nonneg ((mul_le_mul_of_nonneg_left (by
        have hk : 0 ≤ (k : ℝ) := k.val_nonneg
        linarith : (s : ℝ) + k + k ≤ s + 3*k)
      u.val_nonneg).trans h.le)
  · change U.symm (p.val (S 0 + (g (0, p.val 0)).1) - (g (0, p.val 0)).2) = 0
    change g (0,0) = 0 at h0
    simp [p.property.2, h0]

private theorem transform_contraction (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (hg : LipschitzWith k g) (p r : Graph E F) :
    dist (transform S U g p.val) (transform S U g r.val) ≤
      (u * (1 + 2*k) : ℝ≥0) * dist p r := by
  apply dist_le_iff_of_nonempty.mpr
  intro x
  let D := dist p r
  have hd : dist (liftGraph p.val x) (liftGraph r.val x) ≤ D :=
    max_le (by simp [liftGraph, D]) (dist_coe_le_dist x)
  have hj := (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd k.val_nonneg)
  have hb : dist (base S g p.val x) (base S g r.val x) ≤ k * D := by
    unfold base
    rw [dist_add_left]
    exact (le_max_left _ _).trans hj
  have hp := p.property.1.dist_le_mul (base S g p.val x) (base S g r.val x)
  simp only [NNReal.coe_one, one_mul] at hp
  have hpr : dist (p.val (base S g p.val x)) (r.val (base S g r.val x)) ≤ k * D + D :=
    (dist_triangle _ (p.val (base S g r.val x)) _).trans (add_le_add (hp.trans hb)
      (dist_coe_le_dist _))
  apply (U.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
  apply (mul_le_mul hu ((dist_sub_sub_le _ _ _ _).trans
    (add_le_add hpr ((le_max_right _ _).trans hj))) dist_nonneg u.val_nonneg).trans
  push_cast
  dsimp [D]
  ring_nf
  exact le_rfl

/-- The graph transform has a unique bounded, nonexpansive invariant graph
through the origin, including for a dominated center-stable base block. -/
theorem invariantGraph [CompleteSpace F] (hs : ‖S‖ ≤ s)
    (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u) (hg : LipschitzWith k g)
    (h0 : g 0 = 0) (gap : Gap s u k) :
    ∃! p : E →ᵇ F, (LipschitzWith 1 p ∧ p 0 = 0) ∧
      ∀ x, (splitMap S U g (x,p x)).2 = p (splitMap S U g (x,p x)).1 := by
  let T (p : Graph E F) : Graph E F := ⟨_, transform_graph S U g hs hu hg h0 gap p⟩
  have c : ContractingWith (u*(1+2*k)) T :=
    ⟨gap.normal, LipschitzWith.of_dist_le_mul (transform_contraction S U g hu hg)⟩
  have iffFixed (p : Graph E F) : IsFixedPt T p ↔
      ∀ x, (splitMap S U g (x,p.val x)).2 = p.val (splitMap S U g (x,p.val x)).1 := by
    constructor
    · intro h x
      have he := congrArg (fun r : Graph E F => U (r.val x)) h
      change U (U.symm (_ - _)) = U (p.val x) at he
      rw [U.apply_symm_apply] at he
      exact ((sub_eq_iff_eq_add.mp he).symm)
    · intro h
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro x
      apply U.injective
      change U (U.symm (_ - _)) = U (p.val x)
      rw [U.apply_symm_apply, sub_eq_iff_eq_add]
      exact (h x).symm
  let p := c.fixedPoint T
  refine ⟨p.val, ⟨p.property, (iffFixed p).mp c.fixedPoint_isFixedPt⟩, ?_⟩
  intro r hr
  exact congrArg Subtype.val (c.fixedPoint_unique ((iffFixed ⟨r,hr.1⟩).mpr hr.2))


private theorem squeeze_error {X : Type*} {T : X → X} {e : X → ℝ} {c M : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1) (bound : ∀ x, e x ≤ M)
    (step : ∀ b ≥ 0, ∀ x, e x ≤ b → e (T x) ≤ b → e x ≤ c * b) (hM : 0 ≤ M) :
    ∀ x, e x ≤ 0 := by
  have h (n : ℕ) : ∀ x, e x ≤ c^n * M := by
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro x
      simpa [pow_succ', mul_assoc] using
        step (c^n * M) (mul_nonneg (pow_nonneg hc _) hM) x (ih x) (ih (T x))
  intro x
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const M)
    (fun n => h n x)

private theorem bounded_on_graph {p : E →ᵇ F} (hp : LipschitzWith 1 p)
    (inv : ∀ x, (splitMap S U g (x, p x)).2 = p (splitMap S U g (x, p x)).1)
    (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u) (hg : LipschitzWith k g)
    (hn : u * (1 + 2 * k) < 1) {z : E × F} {M : ℝ}
    (hM : ∀ n, ‖((splitMap S U g)^[n] z).2‖ ≤ M) : z.2 = p z.1 := by
  let T := splitMap S U g
  let w (n : ℕ) := T^[n] z
  let e (n : ℕ) := dist (w n).2 (p (w n).1)
  have hw (n : ℕ) : w (n+1) = T (w n) := iterate_succ_apply' T n z
  have bound (n : ℕ) : e n ≤ M + ‖p‖ :=
    (dist_le_norm_add_norm ..).trans (add_le_add (hM n) (p.norm_coe_le_norm _))
  have step (b : ℝ) (_ : 0 ≤ b) (n : ℕ) (h : e n ≤ b) (h' : e (n+1) ≤ b) :
      e n ≤ (u*(1+2*k) : ℝ≥0)*b := by
    let v := w n
    let a := (v.1, p v.1)
    have hd : dist v a ≤ b := max_le (by simp only [dist_self, a]; positivity) h
    have hj := (hg.dist_le_mul v a).trans (mul_le_mul_of_nonneg_left hd k.val_nonneg)
    have hb : dist (T v).1 (T a).1 ≤ k*b := by
      change dist (S v.1 + _) (S v.1 + _) ≤ _
      rw [dist_add_left]
      exact (le_max_left _ _).trans hj
    have hl := hp.dist_le_mul (T v).1 (T a).1
    simp only [NNReal.coe_one, one_mul] at hl
    have hv : dist (T v).2 (T a).2 ≤ b + k*b := by
      rw [show (T a).2 = p (T a).1 from inv v.1]
      exact (dist_triangle _ (p (T v).1) _).trans
        (add_le_add (by simpa only [e,hw] using h') (hl.trans hb))
    have eqv (j : E × F) : U.symm ((T j).2 - (g j).2) = j.2 := by
      change U.symm ((U j.2 + _) - _) = _
      simp
    change dist v.2 a.2 ≤ _
    rw [← eqv v, ← eqv a]
    apply (U.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
    apply (mul_le_mul hu ((dist_sub_sub_le _ _ _ _).trans
      (add_le_add hv ((le_max_right _ _).trans hj))) dist_nonneg u.val_nonneg).trans
    push_cast
    exact le_of_eq (by ring)
  exact dist_le_zero.mp (squeeze_error (T := Nat.succ) (e := e)
    (c := ((u*(1+2*k) : ℝ≥0) : ℝ)) (by positivity) (by exact_mod_cast hn) bound step
    (add_nonneg ((norm_nonneg _).trans (hM 0)) (norm_nonneg _)) 0)

private theorem graph_orbit {p : E →ᵇ F} (hp : LipschitzWith 1 p) (p0 : p 0 = 0)
    (inv : ∀ x, (splitMap S U g (x, p x)).2 = p (splitMap S U g (x, p x)).1)
    (hs : ‖S‖ ≤ s) (hg : LipschitzWith k g) (h0 : g 0 = 0) (x : E) (n : ℕ) :
    ‖(splitMap S U g)^[n] (x,p x)‖ ≤ ((s+k : ℝ≥0) : ℝ)^n * ‖x‖ := by
  have semi : Semiconj (liftGraph p) (base S g p) (splitMap S U g) :=
    fun y => Prod.ext rfl (inv y).symm
  have hz : base S g p 0 = 0 := by
    change g (0,0) = 0 at h0
    simp [base,liftGraph,p0,h0]
  have hl := ((base_lip S g hs hg hp).iterate n).dist_le_mul x 0
  rw [(show IsFixedPt (base S g p) 0 from hz).iterate n, dist_zero_right, dist_zero_right] at hl
  have ht := (lift_lip hp).dist_le_mul ((base S g p)^[n] x) 0
  rw [show liftGraph p 0 = 0 from Prod.ext rfl p0, dist_zero_right, dist_zero_right,
    (semi.iterate_right n).eq] at ht
  simpa [liftGraph] using ht.trans (by simpa using hl)

/-- In every ball about zero the forward trapped set is exactly the graph.
The explicit geometric bound holds from the first iterate. -/
theorem stableGraph_set [CompleteSpace F] (hs : ‖S‖ ≤ s)
    (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u) (hg : LipschitzWith k g)
    (h0 : g 0 = 0) (gap : Gap s u k) (stable : s + k < 1) :
    ∃ p : E →ᵇ F, LipschitzWith 1 p ∧ p 0 = 0 ∧
      (∀ x, (splitMap S U g (x,p x)).2 = p (splitMap S U g (x,p x)).1) ∧
      (∀ x n, ‖(splitMap S U g)^[n] (x,p x)‖ ≤ ((s+k : ℝ≥0) : ℝ)^n * ‖x‖) ∧
      ∀ (r : ℝ) (z : E × F), (∀ n, ‖(splitMap S U g)^[n] z‖ < r) ↔
        ‖z.1‖ < r ∧ z.2 = p z.1 := by
  obtain ⟨p,⟨⟨hp,p0⟩,hi⟩,_⟩ := invariantGraph S U g hs hu hg h0 gap
  have h := graph_orbit S U g hp p0 hi hs hg h0
  refine ⟨p,hp,p0,hi,h, fun r ⟨x,y⟩ => ⟨fun hb => ⟨(norm_fst_le (x,y)).trans_lt (hb 0),
    bounded_on_graph S U g hp hi hu hg gap.normal (fun n => (norm_snd_le _).trans (hb n).le)⟩, ?_⟩⟩
  rintro ⟨hx, hy⟩ n
  change y = p x at hy
  subst y
  exact (h x n).trans_lt ((mul_le_of_le_one_left (norm_nonneg x)
    (pow_le_one₀ (by positivity) (by exact_mod_cast stable.le))).trans_lt hx)

section Secants

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Integrate the differential along the chord from the second endpoint
to the first. This gives continuous divided differences in any dimension. -/
private theorem chord_field {f : P → P} (hf : ContDiff ℝ 1 f) (hl : LipschitzWith k f)
    (h0 : HasFDerivAt f (0 : P →L[ℝ] P) 0) :
    ∃ J : P × P → P →L[ℝ] P, Continuous J ∧ (∀ a, ‖J a‖ ≤ k) ∧
      (∀ x y, J (x,y) (x-y) = f x - f y) ∧ J (0,0) = 0 := by
  let path (a : P × P) (t : ℝ) := a.2 + t • (a.1 - a.2)
  let j (a : P × P) (t : ℝ) := fderiv ℝ f (path a t)
  have cj : Continuous j.uncurry := hf.continuous_fderiv one_ne_zero |>.comp
    (show Continuous (fun a : (P × P) × ℝ => path a.1 a.2) by unfold path; fun_prop)
  have ct (a : P × P) : Continuous (j a) := hf.continuous_fderiv one_ne_zero |>.comp
    (show Continuous (path a) by unfold path; fun_prop)
  refine ⟨fun a => ∫ t in (0:ℝ)..1, j a t,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cj 0 1, ?_, ?_, ?_⟩
  · intro a
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := j a) (fun _ _ => norm_fderiv_le_of_lipschitz ℝ hl)
  · intro x y
    rw [ContinuousLinearMap.intervalIntegral_apply ((ct _).intervalIntegrable ..)]
    have d (t : ℝ) : HasDerivAt (path (x,y)) (x-y) t := by
      simpa [path] using ((hasDerivAt_id t).smul_const (x-y)).const_add y
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := 1) (fun t _ =>
          ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (d t))
      (((ct (x,y)).clm_apply continuous_const).intervalIntegrable ..)
    simpa [j, path, Function.comp_def] using eq
  · simp [j,path,h0.fderiv]

end Secants

private abbrev Lin := E →L[ℝ] F

private def graphLin (A : Lin (E := E) (F := F)) := (ContinuousLinearMap.id ℝ E).prod A

private def jet (V : F →L[ℝ] F) (J : (E × F) →L[ℝ] (E × F)) (A B : E →L[ℝ] F) : E →L[ℝ] F :=
  let H := J.comp (graphLin A)
  V.comp (B.comp (S + (ContinuousLinearMap.fst ℝ E F).comp H) -
    (ContinuousLinearMap.snd ℝ E F).comp H)

private theorem jet_val (V : F →L[ℝ] F) (J : (E × F) →L[ℝ] (E × F)) (A B : E →L[ℝ] F) (v : E) :
    jet S V J A B v = V (B (S v + (J (v,A v)).1) - (J (v,A v)).2) := rfl

private theorem jet_est {V : F →L[ℝ] F} {J : (E × F) →L[ℝ] (E × F)} {A B : E →L[ℝ] F}
    (hs : ‖S‖ ≤ s) (hu : ‖V‖ ≤ u) (hj : ‖J‖ ≤ k) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖jet S V J A B‖ ≤ (u : ℝ)*(s+2*k) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := J.le_opNorm_of_le (show ‖(v,A v)‖ ≤ ‖v‖ from max_le le_rfl
    ((A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))
  have hJ := h.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg v))
  have hS := (S.le_opNorm v).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  rw [jet_val]
  apply (V.le_opNorm _).trans
  apply (mul_le_mul hu ((norm_sub_le _ _).trans (add_le_add ((B.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ((norm_add_le _ _).trans
    (add_le_add hS ((norm_fst_le _).trans hJ))))) ((norm_snd_le _).trans hJ)))
    (norm_nonneg _) u.val_nonneg).trans
  exact le_of_eq (by ring)

private theorem jet_dist {V : F →L[ℝ] F} {J : (E × F) →L[ℝ] (E × F)}
    {A B C D : E →L[ℝ] F} {b : ℝ} (hs : ‖S‖ ≤ s) (hu : ‖V‖ ≤ u) (hj : ‖J‖ ≤ k)
    (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hac : dist A C ≤ b) (hbd : dist B D ≤ b) :
    dist (jet S V J A B) (jet S V J C D) ≤ (u : ℝ)*(s+3*k)*b := by
  have hb := dist_nonneg.trans hac
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let a := J (v,A v)
  let c := J (v,C v)
  have h₁ : ‖a‖ ≤ k*‖v‖ := (J.le_opNorm_of_le (show ‖(v,A v)‖ ≤ ‖v‖ from max_le le_rfl
    ((A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))).trans (by gcongr)
  have h₂ : dist a c ≤ k*(b*‖v‖) := by
    apply (J.dist_le_opNorm _ _).trans
    apply mul_le_mul hj _ dist_nonneg k.val_nonneg
    apply max_le (by simp only [dist_self]; positivity)
    rw [dist_eq_norm] at hac ⊢
    exact ((A-C).le_opNorm v).trans (by gcongr)
  have h₃ : ‖S v + a.1‖ ≤ (s+k : ℝ)*‖v‖ := by
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ((S.le_opNorm v).trans (by gcongr))
      ((norm_fst_le _).trans h₁))
  have h₄ : dist (B (S v + a.1)) (D (S v + a.1)) ≤ b*((s+k : ℝ)*‖v‖) := by
    rw [dist_eq_norm] at hbd ⊢
    exact ((B-D).le_opNorm _).trans (mul_le_mul hbd h₃ (norm_nonneg _) hb)
  have h₅ : dist (D (S v+a.1)) (D (S v+c.1)) ≤ k*(b*‖v‖) := by
    apply (D.dist_le_opNorm _ _).trans
    rw [dist_add_left]
    exact (mul_le_of_le_one_left dist_nonneg hd).trans ((le_max_left _ _).trans h₂)
  change ‖V (_ - _) - V (_ - _)‖ ≤ _
  rw [← dist_eq_norm]
  apply (V.dist_le_opNorm _ _).trans
  apply (mul_le_mul hu ((dist_sub_sub_le _ _ _ _).trans (add_le_add
    ((dist_triangle _ (D (S v+a.1)) _).trans (add_le_add h₄ h₅))
    ((le_max_right _ _).trans h₂))) dist_nonneg u.val_nonneg).trans
  exact le_of_eq (by ring)

private theorem jet_field {X : Type*} [TopologicalSpace X] [CompleteSpace F]
    (V : F →L[ℝ] F) (J : X → (E × F) →L[ℝ] (E × F)) (T : X → X)
    (cj : Continuous J) (ct : Continuous T) (hs : ‖S‖ ≤ s) (hu : ‖V‖ ≤ u)
    (hj : ∀ x, ‖J x‖ ≤ k) (gap : Gap s u k) :
    ∃ D : X →ᵇ (E →L[ℝ] F), (∀ x, ‖D x‖ ≤ 1) ∧
      ∀ x, D x = jet S V (J x) (D x) (D (T x)) := by
  let Y := ↥(Metric.closedBall (0 : X →ᵇ (E →L[ℝ] F)) 1)
  have : CompleteSpace Y := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty Y := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hd (d : Y) (x : X) : ‖d.val x‖ ≤ 1 :=
    (d.val.norm_coe_le_norm x).trans (mem_closedBall_zero_iff.mp d.property)
  have hgap : (u : ℝ)*(s+3*k) < 1 := by exact_mod_cast gap.domination
  have small : (u : ℝ)*(s+2*k) ≤ 1 := by
    have hk : 0 ≤ (k:ℝ) := k.val_nonneg
    exact (mul_le_mul_of_nonneg_left (by linarith) u.val_nonneg).trans hgap.le
  let val (d : Y) (x : X) := jet S V (J x) (d.val x) (d.val (T x))
  have cont (d : Y) : Continuous (val d) := by
    have cg : Continuous (fun x => graphLin (d.val x)) :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ).continuous.comp
        (continuous_const.prodMk d.val.continuous)
    have cH := cj.clm_comp cg
    exact continuous_const.clm_comp (((d.val.continuous.comp ct).clm_comp
      (continuous_const.add (continuous_const.clm_comp cH))).sub (continuous_const.clm_comp cH))
  have nval (d : Y) (x : X) : ‖val d x‖ ≤ 1 :=
    (jet_est S hs hu (hj x) (hd d x) (hd d (T x))).trans small
  let step (d : Y) : Y := ⟨ofNormedAddCommGroup (val d) (cont d) 1 (nval d),
    mem_closedBall_zero_iff.mpr (norm_ofNormedAddCommGroup_le _ zero_le_one _)⟩
  have contr : ContractingWith (u*(s+3*k)) step := by
    refine ⟨gap.domination, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    apply (dist_le (by positivity : 0 ≤ ((u*(s+3*k) : ℝ≥0) : ℝ)*dist a b)).mpr
    intro x
    exact_mod_cast jet_dist S hs hu (hj x) (hd a x) (hd b (T x))
      (dist_coe_le_dist (f := a.val) (g := b.val) x) (dist_coe_le_dist (T x))
  let D := contr.fixedPoint step
  exact ⟨D.val,hd D,fun x => (congrArg (fun d : Y => d.val x) contr.fixedPoint_isFixedPt).symm⟩

private theorem exact_secants {p : E →ᵇ F} (hp : LipschitzWith 1 p)
    (inv : ∀ x, (splitMap S U g (x, p x)).2 = p (splitMap S U g (x, p x)).1)
    (hs : ‖S‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u) (hg : LipschitzWith k g)
    (gap : Gap s u k)
    (J : E × E → (E × F) →L[ℝ] (E × F)) (hj : ∀ a, ‖J a‖ ≤ k)
    (sec : ∀ x y, J (x, y) (x - y, p x - p y) = g (x, p x) - g (y, p y))
    (D : E × E →ᵇ (E →L[ℝ] F)) (hd : ∀ a, ‖D a‖ ≤ 1)
    (fix : ∀ x y, D (x, y) = jet S U.symm.toContinuousLinearMap (J (x, y)) (D (x, y))
      (D (base S g p x, base S g p y))) (x y : E) :
    p x - p y = D (x,y) (x-y) := by
  let X := base S g p
  let err (x y : E) := ‖p x-p y-D (x,y) (x-y)‖
  let c : ℝ := u*(s+3*k)
  have hc : c < 1 := by exact_mod_cast gap.domination
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have estimate (n : ℕ) : ∀ x y, err x y ≤ c^n * 2 * ‖x-y‖ := by
    induction n with
    | zero =>
      intro x y
      have h := hp.dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
      apply (norm_sub_le ..).trans
      have hd' := ((D (x,y)).le_opNorm (x-y)).trans (mul_le_of_le_one_left (norm_nonneg _) (hd _))
      simp only [pow_zero,one_mul]
      linarith
    | succ n ih =>
      intro x y
      let v := x-y
      let w := p x-p y
      let d := D (x,y) v
      let B := D (X x,X y)
      let a := J (x,y) (v,w)
      let b := J (x,y) (v,d)
      have hab : ‖a-b‖ ≤ k * err x y := by
        rw [← dist_eq_norm]
        apply ((J (x,y)).dist_le_opNorm _ _).trans
        apply mul_le_mul (hj _) _ dist_nonneg k.val_nonneg
        exact max_le (by simp [err]) (by rw [dist_eq_norm])
      have coord : X x-X y = S v + a.1 := by
        change S x + (g (x,p x)).1 - (S y + (g (y,p y)).1) = S (x-y) + _
        dsimp [a,v,w]
        rw [sec,S.map_sub]
        change _ = _ + (_ - _)
        abel
      have normal' : w = U.symm ((p (X x)-p (X y)) - a.2) := by
        apply U.injective
        rw [U.apply_symm_apply]
        have h₁ := inv x
        have h₂ := inv y
        change U (p x) + (g (x,p x)).2 = p (X x) at h₁
        change U (p y) + (g (y,p y)).2 = p (X y) at h₂
        dsimp [a,v,w]
        rw [sec,U.map_sub,← h₁,← h₂]
        change _ = _ - (_ - _)
        abel
      have der : d = U.symm (B (S v+b.1)-b.2) :=
        congrArg (fun A : E →L[ℝ] F => A v) (fix x y)
      have hB : ‖B (S v+a.1) - B (S v+b.1)‖ ≤ k*err x y := by
        rw [← dist_eq_norm]
        apply (B.dist_le_opNorm _ _).trans
        rw [dist_add_left]
        apply (mul_le_of_le_one_left dist_nonneg (hd _)).trans
        rw [dist_eq_norm]
        exact (norm_fst_le (a-b)).trans hab
      have hx : ‖X x-X y‖ ≤ ((s:ℝ)+k)*‖v‖ := by
        simpa [dist_eq_norm,v,X] using (base_lip S g hs hg hp).dist_le_mul x y
      have hnext : ‖p (X x)-p (X y)-B (S v+a.1)‖ ≤ c^n*2*(((s:ℝ)+k)*‖v‖) := by
        rw [← coord]
        exact (ih (X x) (X y)).trans (mul_le_mul_of_nonneg_left hx (by positivity))
      have hsnd := (norm_snd_le (a-b)).trans hab
      change ‖w-d‖ ≤ _
      rw [normal',der,← U.symm.map_sub]
      apply (U.symm.toContinuousLinearMap.le_opNorm _).trans
      have regroup : (p (X x)-p (X y)-a.2) - (B (S v+b.1)-b.2) =
          (p (X x)-p (X y)-B (S v+a.1)) + (B (S v+a.1)-B (S v+b.1)) - (a-b).2 := by
        change _ = _ - (a.2-b.2)
        abel
      rw [regroup]
      apply (mul_le_mul hu ((norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
        (add_le_add hnext (hB.trans (mul_le_mul_of_nonneg_left (ih x y) k.val_nonneg))))
        (hsnd.trans (mul_le_mul_of_nonneg_left (ih x y) k.val_nonneg))))
      (norm_nonneg _) u.val_nonneg).trans
      rw [pow_succ]
      dsimp only [v,c]
      ring_nf
      exact le_rfl
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const 2).mul_const ‖x-y‖))
    (fun n => estimate n x y)

/-- The invariant graph is continuously differentiable on the whole cutoff
model. Along its diagonal the continuous secant field gives the derivative. -/
theorem invariantGraph_regular [CompleteSpace E] [CompleteSpace F]
    (hs : ‖S‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (hg : LipschitzWith k g) (h0 : g 0 = 0) (gap : Gap s u k) (smooth : ContDiff ℝ 1 g)
    (dg : HasFDerivAt g (0 : (E × F) →L[ℝ] (E × F)) 0)
    (p : E →ᵇ F) (hp : LipschitzWith 1 p) (p0 : p 0 = 0)
    (inv : ∀ x, (splitMap S U g (x, p x)).2 = p (splitMap S U g (x, p x)).1) :
    ContDiff ℝ 1 p ∧ HasFDerivAt p (0 : E →L[ℝ] F) 0 := by
  obtain ⟨K,hK,nK,sec,K0⟩ := chord_field smooth hg dg
  let J (a : E × E) := K ((a.1,p a.1),(a.2,p a.2))
  let X := base S g p
  let T (a : E × E) := (X a.1,X a.2)
  have cX := (base_lip S g hs hg hp).continuous
  have cJ : Continuous J := by unfold J; fun_prop
  have cT : Continuous T := (cX.comp continuous_fst).prodMk (cX.comp continuous_snd)
  obtain ⟨D,hd,hfix⟩ := jet_field S U.symm.toContinuousLinearMap J T cJ cT hs hu
    (fun _ => nK _) gap
  have ch := exact_secants S U g hp inv hs hu hg gap J (fun _ => nK _)
    (fun x y => sec (x,p x) (y,p y)) D hd (fun x y => hfix (x,y))
  have deriv (x : E) : HasFDerivAt p (D (x,x)) x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hc : Continuous (fun y => D (y, x)) := D.continuous.comp
        (continuous_id.prodMk continuous_const)
    filter_upwards [(Metric.continuousAt_iff'.mp (hc.continuousAt (x := x)) ε hε)] with y hy
    change ‖p y-p x-D (x,x) (y-x)‖ ≤ ε*‖y-x‖
    rw [ch y x]
    apply ((D (y,x)-D (x,x)).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hy.le) (norm_nonneg _)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,
      D.continuous.comp (continuous_id.prodMk continuous_id),
    deriv⟩, ?_⟩
  have hz : X 0 = 0 := by
    change g (0,0) = 0 at h0
    simp [X,base,liftGraph,p0,h0]
  have hJ : J (0,0) = 0 := by
    change K ((0,p 0),(0,p 0)) = 0
    rw [p0]
    exact K0
  have eqn := hfix (0,0)
  change D (0,0) = jet S _ (J (0,0)) (D (0,0)) (D (X 0,X 0)) at eqn
  rw [hz,hJ] at eqn
  have hh := jet_dist S (k := k) (V := U.symm.toContinuousLinearMap) (J := (0 :
      (E × F) →L[ℝ] (E × F)))
    (A := D (0,0)) (B := D (0,0)) (C := 0) (D := 0)
    hs hu (by simp) (hd _) (by simp) le_rfl le_rfl
  rw [← eqn, show jet S U.symm.toContinuousLinearMap 0 0 0 = 0 by ext; simp [jet],
      dist_zero_right] at hh
  have dz : D (0,0) = 0 := by
    by_contra hh'
    have small : (u : ℝ)*(s+3*k) < 1 := by exact_mod_cast gap.domination
    exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hh') small)
  simpa only [dz] using deriv 0

section Center

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The base variables for the backward construction are the center and
unstable coordinates, in that order. -/
def centerCoordinates : ((C × F) × E) ≃L[ℝ] ((E × C) × F) :=
  (ContinuousLinearEquiv.prodComm ℝ (C × F) E).trans (ContinuousLinearEquiv.prodAssoc ℝ E C F).symm

private theorem prodBound (A : E →L[ℝ] E) (B : C →L[ℝ] C) {a b : ℝ≥0}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖A.prodMap B‖ ≤ (max a b : ℝ≥0) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  exact max_le ((A.le_opNorm _).trans (mul_le_mul (ha.trans (by exact_mod_cast le_max_left a b))
    (norm_fst_le _) (norm_nonneg _) (by positivity)))
    ((B.le_opNorm _).trans (mul_le_mul (hb.trans (by exact_mod_cast le_max_right a b))
    (norm_snd_le _) (norm_nonneg _) (by positivity)))

/-- An invariant C¹ graph tangent to the base summand, characterized by
boundedness of the normal component along forward orbits. -/
def TangentGraph (T : E × F → E × F) (p : E → F) : Prop :=
  p 0 = 0 ∧ ContDiff ℝ 1 p ∧ HasFDerivAt p (0 : E →L[ℝ] F) 0 ∧
    (∀ x, (T (x,p x)).2 = p (T (x,p x)).1) ∧
    ∀ z, z.2 = p z.1 ↔ ∃ M : ℝ, ∀ n, ‖(T^[n] z).2‖ ≤ M

private theorem tangent_graph [CompleteSpace E] [CompleteSpace F]
    (hs : ‖S‖ ≤ s) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u) (hg : LipschitzWith k g)
    (h0 : g 0 = 0) (gap : Gap s u k) (smooth : ContDiff ℝ 1 g)
    (dg : HasFDerivAt g (0 : (E × F) →L[ℝ] (E × F)) 0) :
    ∃ p : E →ᵇ F, TangentGraph (splitMap S U g) p := by
  obtain ⟨p,⟨⟨hp,p0⟩,hi⟩,_⟩ := invariantGraph S U g hs hu hg h0 gap
  have h := invariantGraph_regular S U g hs hu hg h0 gap smooth dg p hp p0 hi
  refine ⟨p,p0,h.1,h.2,hi,fun z => ⟨fun hz => ⟨‖p‖,fun n => ?_⟩,?_⟩⟩
  · have semi : Semiconj (liftGraph p) (base S g p) (splitMap S U g) :=
      fun y => Prod.ext rfl (hi y).symm
    have eqn : z = liftGraph p z.1 := Prod.ext rfl hz
    rw [eqn,← (semi.iterate_right n).eq]
    exact p.norm_coe_le_norm _
  · rintro ⟨M,hM⟩
    exact bounded_on_graph S U g hp hi hu hg gap.normal hM

/-- Center-stable and center-unstable graphs for the same cutoff diffeomorphism.
The center block and its inverse may both have norm greater than one. The
reverse Lipschitz bound is computed from the forward perturbation. -/
theorem centerStableUnstableManifolds [CompleteSpace E] [CompleteSpace C] [CompleteSpace F]
    (A : E ≃L[ℝ] E) (B : C ≃L[ℝ] C)
    (T : ((E × C) × F) ≃ₜ ((E × C) × F))
    (f : ((E × C) × F) →ᵇ ((E × C) × F)) {c : ℝ≥0}
    (hT : ∀ z, T z = (A.prodCongr B).prodCongr U z + f z)
    (hinv : ContDiff ℝ 1 T.symm) (hf : LipschitzWith k f) (f0 : f 0 = 0)
    (cf : ContDiff ℝ 1 f) (df : HasFDerivAt f (0 : ((E × C) × F) →L[ℝ] ((E × C) × F)) 0)
    (ha : ‖A.toContinuousLinearMap‖ ≤ s) (hb : ‖B.toContinuousLinearMap‖ ≤ c)
    (hbi : ‖B.symm.toContinuousLinearMap‖ ≤ c) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ u)
    (forward : Gap (max s c) u k)
    (small : k < ‖((A.prodCongr B).prodCongr U).symm.toContinuousLinearMap‖₊⁻¹)
    (backward : let N := ‖((A.prodCongr B).prodCongr U).symm.toContinuousLinearMap‖₊
                Gap (max c u) s (N * k * (N⁻¹ - k)⁻¹)) :
    (∃ p : (E × C) →ᵇ F, TangentGraph T p) ∧
    (∃ p : (C × F) →ᵇ E, TangentGraph (fun z =>
      centerCoordinates.symm (T.symm (centerCoordinates z))) p) := by
  let L := (A.prodCongr B).prodCongr U
  let H : ((C × F) × E) ≃L[ℝ] ((E × C) × F) := centerCoordinates
  let N := ‖L.symm.toContinuousLinearMap‖₊
  let I := (N⁻¹-k)⁻¹
  have cH : Isometry H := Isometry.of_dist_eq fun x y => by
    change max (max _ _) _ = max (max _ _) _
    ac_rfl
  have cHi : Isometry H.symm := Isometry.of_dist_eq fun x y => by
    simpa using (cH.dist_eq (H.symm x) (H.symm y)).symm
  have hanti : AntilipschitzWith I T := by
    have h := L.antilipschitzWith.add_lipschitzWith hf small
    exact (funext hT) ▸ h
  have li := hanti.to_rightInverse T.apply_symm_apply
  let R := fun z => H.symm (T.symm (H z))
  let v := fun z => -H.symm (L.symm (f (T.symm (H z))))
  have cv : ContDiff ℝ 1 v := (H.symm.contDiff.comp (L.symm.contDiff.comp
    (cf.comp (hinv.comp H.contDiff)))).neg
  have lv : LipschitzWith (N*k*I) v := by
    have h := cHi.lipschitzWith.comp (L.symm.toContinuousLinearMap.lipschitzWith.comp
      (hf.comp (li.comp cH.lipschitzWith)))
    have pos : LipschitzWith (N*k*I) (fun z => H.symm (L.symm (f (T.symm (H z))))) := by
      simpa only [Function.comp_def,one_mul,mul_one,mul_assoc] using! h
    exact pos.neg
  have bnd (z) : ‖v z‖ ≤ N*‖f‖ := by
    dsimp [v]
    rw [norm_neg]
    have hn (w) : ‖H.symm w‖ = ‖w‖ := by simpa using cHi.dist_eq w 0
    rw [hn]
    exact L.symm.toContinuousLinearMap.le_opNorm_of_le (f.norm_coe_le_norm _)
  let h := ofNormedAddCommGroup v cv.continuous _ bnd
  let M := (B.symm.prodCongr U.symm).prodCongr A.symm
  have decomp (z) : R z = M z + h z := by
    have eqn := hT (T.symm (H z))
    rw [T.apply_symm_apply] at eqn
    change H z = L (T.symm (H z)) + f (T.symm (H z)) at eqn
    have lin : M z = H.symm (L.symm (H z)) := rfl
    change H.symm (T.symm (H z)) = M z + -H.symm (L.symm (f (T.symm (H z))))
    rw [lin, ← sub_eq_add_neg, ← H.symm.map_sub, ← L.symm.map_sub,
      sub_eq_of_eq_add eqn,L.symm_apply_apply]
  have T0 : T 0 = 0 := by rw [hT,f0,map_zero,add_zero]
  have inv0 : T.symm 0 = 0 := T.injective (by rw [T.apply_symm_apply,T0])
  have v0 : h 0 = 0 := by change -H.symm (L.symm (f (T.symm (H 0)))) = 0; simp [inv0,f0]
  have dv : HasFDerivAt h (0 : ((C × F) × E) →L[ℝ] ((C × F) × E)) 0 := by
    have eq0 : T.symm (H 0) = 0 := by rw [H.map_zero,inv0]
    have df' : HasFDerivAt f (0 : ((E × C) × F) →L[ℝ] ((E × C) × F)) (T.symm (H 0)) :=
      eq0.symm ▸ df
    have d := ((H.symm.toContinuousLinearMap.hasFDerivAt.comp _
        (L.symm.toContinuousLinearMap.hasFDerivAt.comp _
      (df'.comp (0 : (C × F) × E) (((hinv.differentiable one_ne_zero (H 0)).hasFDerivAt).comp
          (0 : (C × F) × E) H.toContinuousLinearMap.hasFDerivAt)))).neg)
    simpa only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,neg_zero] using! d
  constructor
  · obtain ⟨p,hp⟩ := tangent_graph (A.toContinuousLinearMap.prodMap B.toContinuousLinearMap) U f
      (prodBound A.toContinuousLinearMap B.toContinuousLinearMap ha hb)
      hu hf f0 forward cf df
    have eqn : (⇑T) = splitMap (A.toContinuousLinearMap.prodMap B.toContinuousLinearMap)
        U f := funext hT
    exact ⟨p,eqn ▸ hp⟩
  · obtain ⟨p, hp⟩ := tangent_graph (B.symm.toContinuousLinearMap.prodMap
      U.symm.toContinuousLinearMap) A.symm h
      (prodBound B.symm.toContinuousLinearMap U.symm.toContinuousLinearMap hbi hu)
          ha lv v0 backward cv dv
    have eqn : R = splitMap (B.symm.toContinuousLinearMap.prodMap
        U.symm.toContinuousLinearMap) A.symm h := funext decomp
    refine ⟨p, ?_⟩
    change TangentGraph R p
    rwa [eqn]

end Center

/-- The bounded semiconjugacy from the Hartman–Grobman contraction sends
exactly the nonlinear stable graph into the stable linear summand. Its
bounded displacement transports boundedness of entire forward orbits. -/
theorem stableGraph_linearization [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[ℝ] E) (T : E × F ≃ₜ E × F)
    (eqT : ∀ z, T z = (A.prodCongr U) z + g z)
    {q : ℝ≥0} (ha : ‖A.toContinuousLinearMap‖ ≤ q) (hu : ‖U.symm.toContinuousLinearMap‖ ≤ q)
    (hg : LipschitzWith k g) (h0 : g 0 = 0) (gap : Gap q q k) (small : q + k < 1) :
    ∃ (p : E →ᵇ F) (v : (E × F) →ᵇ (E × F)),
      Semiconj (fun z => z+v z) T (A.prodCongr U) ∧
      ∀ z, (z+v z).2 = 0 ↔ z.2 = p z.1 := by
  let L := A.prodCongr U
  let zero : (E × F) →ᵇ (E × F) := 0
  have lz : LipschitzWith 0 zero := LipschitzWith.const _
  have hq : q < 1 := (le_self_add : q ≤ q+k).trans_lt small
  obtain ⟨v,semi,_⟩ := HartmanGrobman.existsUnique_bounded_semiconjugacy A U T g zero eqT
    q 0 ha hu lz (by simpa using hq)
  have comm : Semiconj (fun z => z+v z) T L := fun z => (semi z).trans (add_zero _)
  obtain ⟨p,hp,_p0,hi,hdec,_⟩ := stableGraph_set A.toContinuousLinearMap U g ha hu hg h0 gap small
  have eq : (⇑T) = splitMap A.toContinuousLinearMap U g := funext eqT
  have linear_bound (x : E) (n : ℕ) : ‖L^[n] (x,0)‖ ≤ ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have snd (m : ℕ) : (L^[m] (x,0)).2 = 0 := by
        induction m with
        | zero => rfl
        | succ m h =>
          rw [iterate_succ_apply']
          change U (L^[m] (x,0)).2 = 0
          rw [h,U.map_zero]
      rw [iterate_succ_apply']
      change max ‖A _‖ ‖U _‖ ≤ _
      rw [snd,U.map_zero,norm_zero]
      exact max_le (((A.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ha.trans (by exact_mod_cast hq.le)))).trans
        ((norm_fst_le _).trans ih)) (norm_nonneg _)
  refine ⟨p,v,comm,fun z => ⟨fun hz => ?_,fun hz => ?_⟩⟩
  · apply bounded_on_graph A.toContinuousLinearMap U g hp hi hu hg gap.normal (M := ‖(z+v z).1‖+‖v‖)
    intro n
    apply (norm_snd_le _).trans
    rw [← eq]
    have he := (comm.iterate_right n).eq z
    have he' : T^[n] z = L^[n] (z+v z) - v (T^[n] z) := by
        rw [← he]; exact (add_sub_cancel_right ..).symm
    rw [he']
    apply (norm_sub_le ..).trans
    have eqz : z+v z = ((z+v z).1,0) := Prod.ext rfl hz
    exact add_le_add ((congrArg (fun w => ‖L^[n] w‖) eqz).le.trans (linear_bound _ n))
      (v.norm_coe_le_norm _)
  · let w (n : ℕ) := L^[n] (z+v z)
    have bd (n : ℕ) : ‖(w n).2‖ ≤ ‖z.1‖+‖v‖ := by
      apply (norm_snd_le _).trans
      change ‖L^[n] (z+v z)‖ ≤ _
      rw [← (comm.iterate_right n).eq]
      apply (norm_add_le ..).trans
      refine add_le_add ?_ (v.norm_coe_le_norm _)
      rw [eq,show z = (z.1,p z.1) from Prod.ext rfl hz]
      exact (hdec _ n).trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by positivity) (by exact_mod_cast small.le)))
    apply norm_le_zero_iff.mp
    apply squeeze_error (e := fun n => ‖(w n).2‖) (T := Nat.succ)
      q.val_nonneg (by exact_mod_cast hq) bd
      (fun b _ n _ hn => ?_) (by positivity) 0
    have next : U.symm (w (n+1)).2 = (w n).2 := by
      unfold w
      rw [iterate_succ_apply']
      exact U.symm_apply_apply _
    rw [← next]
    exact (U.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hu hn (norm_nonneg _) q.val_nonneg)

end FormalChem.Dynamics.StableManifold
