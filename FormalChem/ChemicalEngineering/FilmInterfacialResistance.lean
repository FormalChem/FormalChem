module

public import FormalChem.ChemicalEngineering.FilmTheory

/-!
# Finite interfacial resistance in two-film theory

In the same pressure basis as `FilmTheory`, a finite linear kinetic drop at the interface
is added between the two films. The gas and liquid fluxes agree, with no storage or reaction.
The interfacial pressure exceeds the Henry-equivalent liquid pressure by `R * N`.
This signed law applies in both directions. The model is a linear phenomenological extension
of the no-resistance two-film model (Treybal, *Mass-Transfer Operations*, 3rd ed., 1980, Ch. 3;
see the reference in `FilmTheory`). No microscopic rate law or nonlinear interface is derived.

## Physical Scope

- **Premise structure**: `ResistiveFilmModel` gives two positive `FickSlab`s, a
  positive Henry pressure slope, nonnegative kinetic resistance, nonnegative bulk coordinates,
  and a common flux. `ResistiveInterface` records the resulting three scalar drop laws.
- **Physical idealizations**: Constant film coefficients and interfacial resistance,
  planar steady films, no interfacial accumulation or reaction.
- **Validity regime**: Positive gas/liquid conductances and Henry slope, nonnegative
  resistance in the gas pressure basis. The driving force and flux can have either sign.
- **Failure modes**: An active or nonlinear interface, or unequal fluxes due to accumulation,
  need not obey the series formula. Positivity ensures an invertible total resistance.
- **Regime-independent results**: The signed pressure-drop identity holds whenever the
  film coefficients are nonzero and the stated three balance laws hold.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

open Filter Set Topology

noncomputable section

/-- Common signed flux with a linear kinetic pressure drop at the interface. -/
structure ResistiveInterface (kG kL m R pG cL ci pi N : ℝ) : Prop where
  gas : N = kG * (pG - pi)
  liquid : N = kL * (ci - cL)
  kinetic : pi - m * ci = R * N

variable {kG kL m R pG cL ci pi N : ℝ}

/-- The gas-basis resistance, including the independently specified interface resistance. -/
def resistiveTotal (kG kL m R : ℝ) : ℝ :=
  gasResistance kG + liquidResistance kL m + R

/-- The total resistance is strictly positive in the passive-film regime. -/
theorem resistiveTotal_pos (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) (hR : 0 ≤ R) :
    0 < resistiveTotal kG kL m R := by
  unfold resistiveTotal gasResistance liquidResistance
  exact add_pos_of_pos_of_nonneg (add_pos (one_div_pos.mpr hg) (div_pos hm hl)) hR

/-- Solving the total pressure balance for the flux. -/
def resistiveFlux (kG kL m R pG cL : ℝ) : ℝ :=
  (pG - m * cL) / resistiveTotal kG kL m R

/-- The three signed drops telescope; this identity requires no nonzero-flux premise. -/
theorem ResistiveInterface.pressure_balance (hg : kG ≠ 0) (hl : kL ≠ 0)
    (s : ResistiveInterface kG kL m R pG cL ci pi N) :
    pG - m * cL = resistiveTotal kG kL m R * N := by
  have hgas : N / kG = pG - pi := (div_eq_iff hg).2 (by rw [s.gas]; ring)
  have hliq : N / kL = ci - cL := (div_eq_iff hl).2 (by rw [s.liquid]; ring)
  have hg' : gasResistance kG * N = pG - pi := by
    unfold gasResistance
    rw [← hgas]
    ring
  have hl' : liquidResistance kL m * N = m * (ci - cL) := by
    unfold liquidResistance
    rw [← hliq]
    ring
  unfold resistiveTotal
  linear_combination -hg' - hl' + s.kinetic

/-- The physical laws determine the flux and both interface coordinates exactly. -/
theorem resistiveInterface_iff (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) (hR : 0 ≤ R) :
    ResistiveInterface kG kL m R pG cL ci pi N ↔
      N = resistiveFlux kG kL m R pG cL ∧
      ci = cL + N / kL ∧ pi = pG - N / kG := by
  have ht := (resistiveTotal_pos hg hl hm hR).ne'
  constructor
  · intro s
    have hflux : N = resistiveFlux kG kL m R pG cL :=
      (eq_div_iff ht).2 ((mul_comm _ _).trans (s.pressure_balance hg.ne' hl.ne').symm)
    have hliq : N / kL = ci - cL := (div_eq_iff hl.ne').2 (by rw [s.liquid]; ring)
    have hgas : N / kG = pG - pi := (div_eq_iff hg.ne').2 (by rw [s.gas]; ring)
    exact ⟨hflux, by linarith, by linarith⟩
  · rintro ⟨hn, rfl, rfl⟩
    have hb : pG - m * cL = resistiveTotal kG kL m R * N := by
      calc
        pG - m * cL = N * resistiveTotal kG kL m R :=
          ((eq_div_iff ht).1 hn).symm
        _ = _ := mul_comm _ _
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hg.ne']; ring
    · field_simp [hl.ne']; ring
    · unfold resistiveTotal gasResistance liquidResistance at hb
      linear_combination hb

/-- The common flux equals the exact gas-basis driving force divided by the three resistances. -/
theorem ResistiveInterface.flux_eq (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hR : 0 ≤ R) (s : ResistiveInterface kG kL m R pG cL ci pi N) :
    N = (pG - m * cL) / (1 / kG + m / kL + R) := by
  have h := ((resistiveInterface_iff hg hl hm hR).1 s).1
  simpa only [resistiveFlux, resistiveTotal, gasResistance, liquidResistance] using h

/-- Existence and uniqueness of the complete flux/liquid-coordinate/pressure triple. -/
theorem resistiveInterface_existsUnique (hg : 0 < kG) (hl : 0 < kL)
    (hm : 0 < m) (hR : 0 ≤ R) :
    ∃! z : ℝ × ℝ × ℝ, ResistiveInterface kG kL m R pG cL z.2.1 z.2.2 z.1 := by
  let F := resistiveFlux kG kL m R pG cL
  refine ⟨(F, cL + F / kL, pG - F / kG), ?_, ?_⟩
  · exact (resistiveInterface_iff hg hl hm hR).2 ⟨rfl, rfl, rfl⟩
  · intro z hz
    obtain ⟨hN, hC, hP⟩ := (resistiveInterface_iff hg hl hm hR).1 hz
    exact Prod.ext hN (Prod.ext (hC.trans (congrArg (fun x => cL + x / kL) hN))
      (hP.trans (congrArg (fun x => pG - x / kG) hN)))

/-- Exactly the existing equilibrium model is recovered when the kinetic drop vanishes. -/
theorem resistiveInterface_zero_iff :
    ResistiveInterface kG kL m 0 pG cL ci pi N ↔
      SteadyInterface kG kL m pG cL ci pi N := by
  constructor
  · intro s
    exact ⟨s.gas, s.liquid, by simpa [sub_eq_zero] using s.kinetic⟩
  · intro s
    exact ⟨s.gas, s.liquid, by simp [s.equilibrium]⟩

/-- At zero added resistance, the total agrees with the existing reciprocal slope. -/
theorem resistiveTotal_zero (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    resistiveTotal kG kL m 0 = totalResistance kG kL m := by
  simpa [resistiveTotal] using (resistances_in_series hg hl hm).1.symm

/-- At zero resistance the flux agrees with the existing film resistance formula. -/
theorem resistiveFlux_zero (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    resistiveFlux kG kL m 0 pG cL = (pG - m * cL) / totalResistance kG kL m := by
  rw [resistiveFlux, resistiveTotal_zero hg hl hm]

/-- At positive bulk driving force, adding passive resistance strictly reduces flux. -/
theorem resistiveFlux_strictAntiOn (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (h : m * cL < pG) :
    StrictAntiOn (fun r => resistiveFlux kG kL m r pG cL) (Ici 0) := by
  intro r hr t _ hrt
  apply div_lt_div_of_pos_left (sub_pos.mpr h) (resistiveTotal_pos hg hl hm hr)
  exact add_lt_add_right hrt _

/-- At negative bulk driving force, adding passive resistance strictly raises signed flux. -/
theorem resistiveFlux_strictMonoOn (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (h : pG < m * cL) :
    StrictMonoOn (fun r => resistiveFlux kG kL m r pG cL) (Ici 0) := by
  intro r hr t _ hrt
  have hd := div_lt_div_of_pos_left (sub_pos.mpr h) (resistiveTotal_pos hg hl hm hr)
    (add_lt_add_right hrt (gasResistance kG + liquidResistance kL m))
  simpa only [resistiveFlux, resistiveTotal, ← neg_sub (m * cL) pG, neg_div, neg_lt_neg_iff]
    using hd

/-- Zero driving force yields zero flux, including with finite resistance. -/
theorem resistiveFlux_zero_drive (kG kL m R cL : ℝ) :
    resistiveFlux kG kL m R (m * cL) cL = 0 := by
  simp [resistiveFlux]

/-- The signed flux tends to zero as the interface resistance grows without bound. -/
theorem resistiveFlux_limit (kG kL m pG cL : ℝ) :
    Tendsto (fun r => resistiveFlux kG kL m r pG cL) atTop (𝓝 0) := by
  unfold resistiveFlux resistiveTotal
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- A nonzero steady flux realizes a strictly positive interfacial kinetic drop. -/
theorem resistiveInterface_nonempty : ResistiveInterface 2 4 2 1 6 1 (3 / 2) 5 2 := by
  constructor <;> norm_num

open Chemlib.Foundations.LinearTransportLaw

/-- Two planar Fick slabs with common flux and a passive linear kinetic interface.
The Henry slope is pressure per liquid coordinate, rather than its reciprocal. -/
structure ResistiveFilmModel where
  /-- Gas-film slab in pressure coordinates. -/
  gas : FickSlab
  /-- Liquid-film slab in its own driving coordinates. -/
  liquid : FickSlab
  /-- Pressure per liquid coordinate at local Henry equilibrium. -/
  slope : ℝ
  slope_pos : 0 < slope
  /-- Kinetic resistance in the gas pressure basis. -/
  resistance : ℝ
  resistance_nonneg : 0 ≤ resistance
  /-- Bulk gas coordinate. -/
  bulkP : ℝ
  /-- Bulk liquid coordinate. -/
  bulkC : ℝ
  bulkP_nonneg : 0 ≤ bulkP
  bulkC_nonneg : 0 ≤ bulkC
  /-- Actual gas-side interface coordinate. -/
  surfaceP : ℝ
  /-- Actual liquid-side interface coordinate. -/
  surfaceC : ℝ
  /-- Common signed flux. -/
  flux : ℝ
  gas_flux : J gas (bulkP - surfaceP) = flux
  liquid_flux : J liquid (surfaceC - bulkC) = flux
  kinetic : surfaceP - slope * surfaceC = resistance * flux

namespace ResistiveFilmModel

variable (a : ResistiveFilmModel)

/-- The Fick slab laws imply the scalar finite-resistance interface laws. -/
theorem steady :
    ResistiveInterface (a.gas.D / a.gas.thickness) (a.liquid.D / a.liquid.thickness)
      a.slope a.resistance a.bulkP a.bulkC a.surfaceC a.surfaceP a.flux := by
  exact ⟨a.gas_flux.symm.trans (linear _ _), a.liquid_flux.symm.trans (linear _ _), a.kinetic⟩

/-- The typed Fick model has the exact flux with both film conductances fixed by geometry. -/
theorem flux_eq :
    a.flux = (a.bulkP - a.slope * a.bulkC) /
      (1 / (a.gas.D / a.gas.thickness) + a.slope / (a.liquid.D / a.liquid.thickness) +
        a.resistance) :=
  a.steady.flux_eq (div_pos a.gas.D_pos a.gas.thickness_pos)
    (div_pos a.liquid.D_pos a.liquid.thickness_pos) a.slope_pos a.resistance_nonneg

/-- With zero kinetic resistance the typed films satisfy the original equilibrium law. -/
theorem idealInterface (h : a.resistance = 0) :
    SteadyInterface (a.gas.D / a.gas.thickness) (a.liquid.D / a.liquid.thickness)
      a.slope a.bulkP a.bulkC a.surfaceC a.surfaceP a.flux := by
  apply resistiveInterface_zero_iff.mp
  simpa only [h] using a.steady

end ResistiveFilmModel

/-- A passive finite-resistance absorption example with nonzero flux:
two films of unit thickness, conductances 2 and 4, slope 2, resistance 1,
bulk coordinates 6 and 1, interface coordinates 5 and 3/2, and flux 2. -/
theorem resistiveFilmModel_nonempty : Nonempty ResistiveFilmModel := by
  refine ⟨⟨⟨2, 1, by norm_num, one_pos⟩, ⟨4, 1, by norm_num, one_pos⟩,
    2, by norm_num, 1, by norm_num, 6, 1, by norm_num, by norm_num,
    5, 3 / 2, 2, ?_, ?_, ?_⟩⟩
  · rw [linear]
    norm_num [L]
  · rw [linear]
    norm_num [L]
  · norm_num

end
end FormalChem.ChemicalEngineering.FilmTheory
