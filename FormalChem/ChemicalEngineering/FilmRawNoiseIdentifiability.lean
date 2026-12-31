module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance

/-!
# Exact bounded-error compatibility for passive two-film transfer

The native gas-basis driving force and flux satisfy the signed linear
pressure balance. Independent absolute error intervals on the measured
driving force and flux therefore give two exact linear resistance
inequalities. A significant-flux row is precisely what bounds the fitted
nonnegative resistance coordinates, provided the feasible set is nonempty.

## Physical Scope

- The native passive steady two-film interface and its pressure basis are
  reused unchanged. Both signed directions and zero flux are permitted.
- Film thicknesses and Henry slope are exact positive values. The unknown
  affine coefficients are inverse gas diffusivity, slope divided by liquid
  diffusivity, and nonnegative kinetic resistance.
- The closed nonnegative coefficient domain includes limiting zero film
  resistance; finite positive diffusivity corresponds to strictly positive
  film coefficients, stated separately in native realizations.
- Each measured driving force and flux has a nonnegative independent
  absolute error tolerance. Witnesses may differ from row to row, not
  between equations within a row.
- No surface-coordinate positivity is imposed beyond the existing native
  interface model. No shared sensor bias, uncertainty distribution,
  statistical confidence, chemical reaction, nonlinear interface, or
  empirical identification assertion is introduced.

Reference: native FilmTheory and FilmInterfacialResistance (Treybal,
*Mass-Transfer Operations*, 3rd ed., Ch. 3). The observation elimination
below is elementary interval arithmetic on the native pressure balance.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmRawNoiseIdentifiability

open FilmTheory

noncomputable section

/-- The raw signed driving force and flux can both lie in their stated error
intervals while satisfying one exact resistance equation. -/
def RawCompatible (T d y δ ε : ℝ) : Prop :=
  ∃ D N : ℝ, D = T * N ∧ |D - d| ≤ δ ∧ |N - y| ≤ ε

/-- An explicit common point of the two driving-force intervals realizes
every feasible observation. The same realized drive sets the flux. -/
theorem raw_witness {T d y δ ε : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : (y - ε) * T ≤ d + δ ∧ d - δ ≤ (y + ε) * T) :
    let D := max (d - δ) ((y - ε) * T)
    let N := D / T
    D = T * N ∧ |D - d| ≤ δ ∧ |N - y| ≤ ε := by
  let D := max (d - δ) ((y - ε) * T)
  have hDl : d - δ ≤ D := le_max_left _ _
  have hDu : D ≤ d + δ := max_le (by linarith only [hδ]) h.1
  have hNl : y - ε ≤ D / T :=
    (le_div_iff₀ hT).mpr (le_max_right _ _)
  have hNu : D / T ≤ y + ε := (div_le_iff₀ hT).mpr
    (max_le h.2 (mul_le_mul_of_nonneg_right (by linarith only [hε]) hT.le))
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [mul_comm T, div_mul_cancel₀ _ hT.ne']
  · linarith only [hDl]
  · linarith only [hDu]
  · linarith only [hNl]
  · linarith only [hNu]

/-- Exact elimination of the latent drive and flux, with no division by
a measured flux and no assumption about its sign. -/
theorem raw_observation_iff {T d y δ ε : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    RawCompatible T d y δ ε ↔ (y - ε) * T ≤ d + δ ∧ d - δ ≤ (y + ε) * T := by
  constructor
  · rintro ⟨D, N, hDN, hD, hN⟩
    have hd := abs_le.mp hD
    have hn := abs_le.mp hN
    have hl : (y - ε) * T ≤ N * T :=
      mul_le_mul_of_nonneg_right (by linarith only [hn.1]) hT.le
    have hu : N * T ≤ (y + ε) * T :=
      mul_le_mul_of_nonneg_right (by linarith only [hn.2]) hT.le
    rw [mul_comm N T, ← hDN] at hl hu
    exact ⟨by linarith only [hd.2, hl], by linarith only [hd.1, hu]⟩
  · intro h
    exact ⟨_, _, raw_witness hT hδ hε h⟩

/-- Gas-basis affine total resistance; positivity follows in the finite-diffusivity regime. -/
def affineTotal (a b R x z : ℝ) : ℝ := a * x + b * z + R

theorem affine_total_pos {a b R x z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) (hx : 0 < x) (hz : 0 < z) :
    0 < affineTotal a b R x z := by
  unfold affineTotal
  exact add_pos_of_pos_of_nonneg (add_pos (mul_pos ha hx) (mul_pos hb hz)) hR

/-- The native finite film conductances give the affine gas-basis resistance. -/
theorem native_affine_total {a b R x z s : ℝ} (hs : s ≠ 0) :
    resistiveTotal (1 / (a * x)) (s / (b * z)) s R = affineTotal a b R x z := by
  unfold resistiveTotal gasResistance liquidResistance affineTotal
  rw [one_div_one_div, div_div_eq_mul_div, mul_comm s, mul_div_cancel_right₀ _ hs]

/-- Raw observation compatibility is equivalent to the full native signed
interface law with nonnegative bulk coordinates and realized interface values. -/
theorem native_raw_iff {kG kL s R d y δ ε : ℝ}
    (hg : 0 < kG) (hl : 0 < kL) (hs : 0 < s) (hR : 0 ≤ R) :
    RawCompatible (resistiveTotal kG kL s R) d y δ ε ↔
      ∃ pG cL ci pi N : ℝ, 0 ≤ pG ∧ 0 ≤ cL ∧
        ResistiveInterface kG kL s R pG cL ci pi N ∧
        |pG - s * cL - d| ≤ δ ∧ |N - y| ≤ ε := by
  constructor
  · rintro ⟨D, N, hDN, hD, hN⟩
    let pG := max D 0
    let cL := max (-D) 0 / s
    have hpG : 0 ≤ pG := le_max_right _ _
    have hcL : 0 ≤ cL := div_nonneg (le_max_right _ _) hs.le
    have hdrive : pG - s * cL = D := by
      dsimp [pG, cL]
      have h : s * (max (-D) 0 / s) = max (-D) 0 := by
        rw [mul_comm s, div_mul_cancel₀ _ hs.ne']
      rw [h]
      rcases le_total 0 D with hDpos | hDneg
      · simp [max_eq_left hDpos, max_eq_right (neg_nonpos.mpr hDpos)]
      · simp [max_eq_right hDneg, max_eq_left (neg_nonneg.mpr hDneg)]
    have hT := resistiveTotal_pos hg hl hs hR
    have hflux : N = resistiveFlux kG kL s R pG cL := by
      unfold resistiveFlux
      rw [hdrive]
      exact (eq_div_iff hT.ne').mpr ((mul_comm _ _).trans hDN.symm)
    refine ⟨pG, cL, cL + N / kL, pG - N / kG, N, hpG, hcL, ?_, ?_, hN⟩
    · exact (resistiveInterface_iff hg hl hs hR).mpr ⟨hflux, rfl, rfl⟩
    · rw [hdrive]
      exact hD
  · rintro ⟨pG, cL, ci, pi, N, _, _, h, hD, hN⟩
    exact ⟨pG - s * cL, N, h.pressure_balance hg.ne' hl.ne', hD, hN⟩

/-- The exact interval test is a necessary and sufficient native two-film
interface observation at positive thicknesses and finite diffusivities. -/
theorem native_affine_observation_iff {a b R x z s d y δ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) (hx : 0 < x) (hz : 0 < z) (hs : 0 < s)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    (∃ pG cL ci pi N : ℝ, 0 ≤ pG ∧ 0 ≤ cL ∧
      ResistiveInterface (1 / (a * x)) (s / (b * z)) s R pG cL ci pi N ∧
      |pG - s * cL - d| ≤ δ ∧ |N - y| ≤ ε) ↔
      (y - ε) * affineTotal a b R x z ≤ d + δ ∧
        d - δ ≤ (y + ε) * affineTotal a b R x z := by
  have h := native_raw_iff (kG := 1 / (a * x)) (kL := s / (b * z))
    (d := d) (y := y) (δ := δ) (ε := ε) (by positivity) (by positivity) hs hR
  rw [← h, native_affine_total hs.ne']
  exact raw_observation_iff (affine_total_pos ha hb hR hx hz) hδ hε

/-- A typed native physical film model whose actual drive and flux meet the
measurement errors supplies a witness of the affine observation. -/
theorem typed_film_compatible (f : ResistiveFilmModel) {d y δ ε : ℝ}
    (hD : |f.bulkP - f.slope * f.bulkC - d| ≤ δ) (hN : |f.flux - y| ≤ ε) :
    RawCompatible (affineTotal (1 / f.gas.D) (f.slope / f.liquid.D) f.resistance
      f.gas.thickness f.liquid.thickness) d y δ ε := by
  have h := f.steady.pressure_balance
    (div_pos f.gas.D_pos f.gas.thickness_pos).ne'
    (div_pos f.liquid.D_pos f.liquid.thickness_pos).ne'
  have hT : resistiveTotal (f.gas.D / f.gas.thickness) (f.liquid.D / f.liquid.thickness)
      f.slope f.resistance =
      affineTotal (1 / f.gas.D) (f.slope / f.liquid.D) f.resistance
        f.gas.thickness f.liquid.thickness := by
    unfold resistiveTotal gasResistance liquidResistance affineTotal
    rw [one_div_div, div_div_eq_mul_div]
    ring
  rw [hT] at h
  exact ⟨f.bulkP - f.slope * f.bulkC, f.flux, h, hD, hN⟩

/-- When the flux interval contains zero, increasing the positive resistance
cannot destroy an already feasible row. -/
theorem insignificant_mono {T U d y δ ε : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hsmall : |y| ≤ ε)
    (h : RawCompatible T d y δ ε) : RawCompatible U d y δ ε := by
  have hU := hT.trans_le hTU
  have hy := abs_le.mp hsmall
  have hneg : y - ε ≤ 0 := sub_nonpos.mpr hy.2
  have hpos : 0 ≤ y + ε := by linarith only [hy.1]
  have hb := (raw_observation_iff hT hδ hε).mp h
  exact (raw_observation_iff hU hδ hε).mpr
    ⟨(mul_le_mul_of_nonpos_left hTU hneg).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_left hTU hpos)⟩

/-- Exact upper resistance endpoint of a significant-flux row (denominator
is positive when the corresponding sign branch is significant). -/
def significantUpper (d y δ ε : ℝ) : ℝ :=
  if 0 ≤ y then (d + δ) / (y - ε) else (δ - d) / (-y - ε)

/-- Every feasible positive resistance in a significant-flux row is at most
the exact signed upper endpoint. -/
theorem significant_upper_bound {T d y δ ε : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hsig : ε < |y|) (h : RawCompatible T d y δ ε) :
    T ≤ significantUpper d y δ ε := by
  have hb := (raw_observation_iff hT hδ hε).mp h
  unfold significantUpper
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    have hp : 0 < y - ε := sub_pos.mpr (by simpa only [abs_of_nonneg hy] using hsig)
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hb.1)
  · rw [ite_eq_right hy]
    have hp : 0 < -y - ε := sub_pos.mpr (by simpa only [abs_of_neg (lt_of_not_ge hy)]
      using hsig)
    apply (le_div_iff₀ hp).mpr
    nlinarith only [hb.2]

/-- A significant row's upper endpoint is itself feasible whenever the row
has any feasible positive resistance. -/
theorem significant_upper_attained {T d y δ ε : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hsig : ε < |y|) (h : RawCompatible T d y δ ε) :
    0 < significantUpper d y δ ε ∧
      RawCompatible (significantUpper d y δ ε) d y δ ε := by
  let U := significantUpper d y δ ε
  have hTU : T ≤ U := significant_upper_bound hT hδ hε hsig h
  have hU : 0 < U := hT.trans_le hTU
  refine ⟨hU, (raw_observation_iff hU hδ hε).mpr ?_⟩
  have hb := (raw_observation_iff hT hδ hε).mp h
  by_cases hy : 0 ≤ y
  · have hp : 0 < y - ε := sub_pos.mpr (by simpa only [abs_of_nonneg hy] using hsig)
    have he : (y - ε) * U = d + δ := by
      dsimp only [U, significantUpper]
      rw [ite_eq_left hy, mul_comm, div_mul_cancel₀ _ hp.ne']
    exact ⟨he.le, hb.2.trans (mul_le_mul_of_nonneg_left hTU (add_nonneg hy hε))⟩
  · have hp : 0 < -y - ε := sub_pos.mpr (by simpa only [abs_of_neg (lt_of_not_ge hy)]
      using hsig)
    have he : (-y - ε) * U = δ - d := by
      dsimp only [U, significantUpper]
      rw [ite_eq_right hy, mul_comm, div_mul_cancel₀ _ hp.ne']
    have hneg : y - ε ≤ 0 := sub_nonpos.mpr ((lt_of_not_ge hy).le.trans hε)
    exact ⟨(mul_le_mul_of_nonpos_left hTU hneg).trans hb.1, by nlinarith only [he]⟩

/-- Feasible affine resistance coordinates over a finite set of independent
rectangular observations. The closed orthant includes limiting zero film
coefficients; every observed total resistance is strictly positive. -/
def FeasibleRawFilm {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (a b R : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ R ∧ ∀ i ∈ S, 0 < affineTotal a b R (x i) (z i) ∧
    RawCompatible (affineTotal a b R (x i) (z i)) (d i) (y i) (δ i) (ε i)

/-- The feasible set is exactly the positive-total part of an intersection
of the two affine half-spaces per observed row. -/
theorem feasible_linear_iff {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (hδ : ∀ i ∈ S, 0 ≤ δ i) (hε : ∀ i ∈ S, 0 ≤ ε i) (a b R : ℝ) :
    FeasibleRawFilm S x z d y δ ε a b R ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ R ∧ ∀ i ∈ S, 0 < affineTotal a b R (x i) (z i) ∧
        (y i - ε i) * affineTotal a b R (x i) (z i) ≤ d i + δ i ∧
        d i - δ i ≤ (y i + ε i) * affineTotal a b R (x i) (z i) := by
  constructor
  · rintro ⟨ha, hb, hR, h⟩
    refine ⟨ha, hb, hR, ?_⟩
    intro i hi
    exact ⟨(h i hi).1, (raw_observation_iff (h i hi).1 (hδ i hi) (hε i hi)).mp (h i hi).2⟩
  · rintro ⟨ha, hb, hR, h⟩
    refine ⟨ha, hb, hR, ?_⟩
    intro i hi
    exact ⟨(h i hi).1, (raw_observation_iff (h i hi).1 (hδ i hi) (hε i hi)).mpr (h i hi).2⟩

/-- The explicit row witnesses can be chosen as simultaneous functions on
all rows, with no change to the common fitted coefficients. -/
theorem feasible_simultaneous_witnesses {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (hδ : ∀ i ∈ S, 0 ≤ δ i) (hε : ∀ i ∈ S, 0 ≤ ε i) (a b R : ℝ) :
    FeasibleRawFilm S x z d y δ ε a b R ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ R ∧ ∃ D N : ι → ℝ, ∀ i ∈ S,
        0 < affineTotal a b R (x i) (z i) ∧
        D i = affineTotal a b R (x i) (z i) * N i ∧
        |D i - d i| ≤ δ i ∧ |N i - y i| ≤ ε i := by
  constructor
  · rintro ⟨ha, hb, hR, h⟩
    let T (i : ι) := affineTotal a b R (x i) (z i)
    let D (i : ι) := max (d i - δ i) ((y i - ε i) * T i)
    let N (i : ι) := D i / T i
    refine ⟨ha, hb, hR, D, N, ?_⟩
    intro i hi
    have hb := (raw_observation_iff (h i hi).1 (hδ i hi) (hε i hi)).mp (h i hi).2
    exact ⟨(h i hi).1, raw_witness (h i hi).1 (hδ i hi) (hε i hi) hb⟩
  · rintro ⟨ha, hb, hR, D, N, h⟩
    exact ⟨ha, hb, hR, fun i hi => ⟨(h i hi).1, D i, N i, (h i hi).2⟩⟩

/-- If all measured flux bands contain zero, the feasible set in the closed
nonnegative orthant is upward closed in each of the three coordinates. -/
theorem feasible_upward {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hz : ∀ i ∈ S, 0 < z i)
    (hδ : ∀ i ∈ S, 0 ≤ δ i) (hε : ∀ i ∈ S, 0 ≤ ε i)
    (hsmall : ∀ i ∈ S, |y i| ≤ ε i) {a b R a' b' R' : ℝ}
    (haa : a ≤ a') (hbb : b ≤ b') (hRR : R ≤ R')
    (h : FeasibleRawFilm S x z d y δ ε a b R) :
    FeasibleRawFilm S x z d y δ ε a' b' R' := by
  refine ⟨h.1.trans haa, h.2.1.trans hbb, h.2.2.1.trans hRR, ?_⟩
  intro i hi
  have ht : affineTotal a b R (x i) (z i) ≤ affineTotal a' b' R' (x i) (z i) := by
    unfold affineTotal
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right haa (hx i hi).le)
      (mul_le_mul_of_nonneg_right hbb (hz i hi).le)) hRR
  have hb := h.2.2.2 i hi
  exact ⟨hb.1.trans_le ht, insignificant_mono hb.1 ht (hδ i hi) (hε i hi) (hsmall i hi) hb.2⟩

/-- With a nonempty feasible set and no significant flux row, every
resistance coordinate is simultaneously unbounded above. -/
theorem insignificant_axes_unbounded {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hz : ∀ i ∈ S, 0 < z i)
    (hδ : ∀ i ∈ S, 0 ≤ δ i) (hε : ∀ i ∈ S, 0 ≤ ε i)
    (hsmall : ∀ i ∈ S, |y i| ≤ ε i)
    (hne : ∃ a b R, FeasibleRawFilm S x z d y δ ε a b R) :
    ∀ L : ℝ, ∃ a b R, FeasibleRawFilm S x z d y δ ε a b R ∧ L < a ∧ L < b ∧ L < R := by
  obtain ⟨a, b, R, h⟩ := hne
  intro L
  let a' := max a L + 1
  let b' := max b L + 1
  let R' := max R L + 1
  have haa : a ≤ a' := (le_max_left a L).trans (by dsimp [a']; linarith)
  have hbb : b ≤ b' := (le_max_left b L).trans (by dsimp [b']; linarith)
  have hRR : R ≤ R' := (le_max_left R L).trans (by dsimp [R']; linarith)
  refine ⟨a', b', R', feasible_upward S x z d y δ ε hx hz hδ hε hsmall haa hbb hRR h, ?_, ?_, ?_⟩
  · exact (le_max_right a L).trans_lt (by dsimp [a']; linarith)
  · exact (le_max_right b L).trans_lt (by dsimp [b']; linarith)
  · exact (le_max_right R L).trans_lt (by dsimp [R']; linarith)

/-- Exact coordinate boundedness criterion, without arbitrary external
upper constraints or a lower bound on measured flux imposed by the model. -/
theorem feasible_bounded_iff {ι : Type*} (S : Finset ι) (x z d y δ ε : ι → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hz : ∀ i ∈ S, 0 < z i)
    (hδ : ∀ i ∈ S, 0 ≤ δ i) (hε : ∀ i ∈ S, 0 ≤ ε i)
    (hne : ∃ a b R, FeasibleRawFilm S x z d y δ ε a b R) :
    (∃ A B C : ℝ, ∀ a b R, FeasibleRawFilm S x z d y δ ε a b R →
      a ≤ A ∧ b ≤ B ∧ R ≤ C) ↔ ∃ i ∈ S, ε i < |y i| := by
  constructor
  · rintro ⟨A, B, C, h⟩
    by_contra! hn
    obtain ⟨a, b, R, hf, ha, _, _⟩ :=
      insignificant_axes_unbounded S x z d y δ ε hx hz hδ hε hn hne A
    exact (not_lt_of_ge (h a b R hf).1) ha
  · rintro ⟨i, hi, hsig⟩
    let U := significantUpper (d i) (y i) (δ i) (ε i)
    refine ⟨U / x i, U / z i, U, ?_⟩
    intro a b R h
    have ha := h.1
    have hb := h.2.1
    have hR := h.2.2.1
    have hrow := h.2.2.2 i hi
    have hT : affineTotal a b R (x i) (z i) ≤ U :=
      significant_upper_bound hrow.1 (hδ i hi) (hε i hi) hsig hrow.2
    have hax : 0 ≤ a * x i := mul_nonneg ha (hx i hi).le
    have hbz : 0 ≤ b * z i := mul_nonneg hb (hz i hi).le
    unfold affineTotal at hT
    exact ⟨(le_div_iff₀ (hx i hi)).mpr (by linarith only [hT, hbz, hR]),
      (le_div_iff₀ (hz i hi)).mpr (by linarith only [hT, hax, hR]),
      by linarith only [hT, hax, hbz]⟩

/-- Exact zero drive and flux place no upper bound on any positive total. -/
theorem zero_drive_flux_control {T : ℝ} (_hT : 0 < T) :
    RawCompatible T 0 0 0 0 := ⟨0, 0, by simp, by simp, by simp⟩

/-- Zero reported flux with nonzero allowed flux can still force a positive
lower resistance; it need not bound the resistance above. -/
theorem zero_flux_band_control {T : ℝ} (hT : 0 < T) :
    RawCompatible T 1 0 0 1 ↔ 1 ≤ T := by
  rw [raw_observation_iff hT (by norm_num) (by norm_num)]
  constructor
  · intro h
    linarith only [h.2]
  · intro h
    constructor <;> linarith

/-- A negative signed flux is just as informative as a positive one. Exact
calibration band at d=-6,y=-2,δ=1,ε=1/2 is [2,14/3]. -/
theorem negative_flux_band_control {T : ℝ} (hT : 0 < T) :
    RawCompatible T (-6) (-2) 1 (1 / 2) ↔ 2 ≤ T ∧ T ≤ 14 / 3 := by
  rw [raw_observation_iff hT (by norm_num) (by norm_num)]
  constructor
  · intro h
    constructor <;> linarith only [h.1, h.2]
  · intro h
    constructor <;> linarith only [h.1, h.2]

end

end FormalChem.ChemicalEngineering.FilmRawNoiseIdentifiability
