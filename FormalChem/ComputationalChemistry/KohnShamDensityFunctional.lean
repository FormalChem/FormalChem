import Chemlib.QuantumChemistry.VariationalPrinciple
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite-lattice Kohn–Sham theory

## ModelAssumptions

The interacting states may be wavefunctions or ensembles. The one-body variable is a real
density matrix: its diagonal is the site density, orthogonal conjugation rotates the
orbitals at fixed occupations, and adding a normalized rank-one projector changes one
occupation. The variational searches are over representable densities. Attainment is
explicit where a minimizing state is used.

The kinetic matrix and Hartree kernel are symmetric. In the variational bridge, the
normalized active orbital has a simple occupation and lies in the kernel of the background.
The relaxed energy attains its frozen trial bound at the reference occupation.
Janak's derivative is taken inside a fractional-occupation branch at a differentiability
point of the relaxed energy. At integer particle number the adjacent stable sectors
supply separate affine ensemble branches. Each `FrontierBranch` takes an explicitly
supplied active orbital, core orthogonal projector (trace equal to the lower integer
particle count), and Hamiltonian/XC data on the fractional segment; `fundamental_gap`
takes explicitly supplied left and right frontier branches, a limiting target orbital
`φ` with eigenvalue `LUMO`, and a spatially uniform limiting KS matrix jump
`diagonal (fun _ => Δ)` (without separately formalizing global spectral ordering of
occupied/virtual subspaces or enforcing shared Hamiltonian/XC data across branches).

References include Kohn–Sham (1965, DOI 10.1103/PhysRev.140.A1133), Janak
(1978, DOI 10.1103/PhysRevB.18.7165) and Perdew–Parr–Levy–Balduz
(1982, DOI 10.1103/PhysRevLett.49.1691).
-/

noncomputable section

namespace FormalChem.ComputationalChemistry.KohnShamDensityFunctional

open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} [Fintype ι]
abbrev OneBody (ι : Type*) := Matrix ι ι ℝ

/-- Internal energies on the fibre over a density. The type of states carries admissibility. -/
def fibre {S R : Type*} (density : S → R) (internal : S → ℝ) (ρ : R) : Set ℝ :=
  internal '' {s | density s = ρ}

def levy {S R : Type*} (density : S → R) (internal : S → ℝ) (ρ : R) : ℝ :=
  sInf (fibre density internal ρ)

/-- The constrained-search energy bounds every representable density from below by the
ground energy and attains that bound at the ground-state density. -/
theorem levy_ground {S R : Type*} (ρ : S → R) (u : S → ℝ) (v : R → ℝ) (g : S)
    (hg : ∀ s, u g + v (ρ g) ≤ u s + v (ρ s)) :
    (∀ s, u g + v (ρ g) ≤ levy ρ u (ρ s) + v (ρ s)) ∧ levy ρ u (ρ g) = u g := by
  have lower (s : S) : u g + v (ρ g) - v (ρ s) ∈ lowerBounds (fibre ρ u (ρ s)) := by
    rintro _ ⟨x, hx, rfl⟩
    change ρ x = ρ s at hx
    linarith [hx ▸ hg x]
  have bound (s : S) := le_csInf (show (fibre ρ u (ρ s)).Nonempty from ⟨_, s, rfl, rfl⟩) (lower s)
  refine ⟨fun s => sub_le_iff_le_add.mp (bound s), le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨_, lower g⟩ ⟨g, rfl, rfl⟩
  · simpa [levy] using bound g

/-- External plus kinetic energy, classical Hartree energy and exchange-correlation energy. -/
def hartree (W : OneBody ι) (ρ : ι → ℝ) : ℝ := (ρ ⬝ᵥ W *ᵥ ρ) / 2

def energy (T W : OneBody ι) (v : ι → ℝ) (xc : (ι → ℝ) → ℝ) (D : OneBody ι) : ℝ :=
  (T * D).trace + v ⬝ᵥ D.diag + hartree W D.diag + xc D.diag

def exactXC {S : Type*} (ρ : S → ι → ℝ) (u : S → ℝ) (admissible : Set (OneBody ι))
    (T W : OneBody ι) (r : ι → ℝ) : ℝ :=
  levy ρ u r - levy (fun D : admissible => D.val.diag) (fun D => (T * D.val).trace) r -
    hartree W r

/-- On a common density fibre the KS orbital energy exceeds the interacting density
functional by exactly the excess of its kinetic energy above the noninteracting search. -/
theorem ks_search_decomposition {S : Type*} (ρ : S → ι → ℝ) (u : S → ℝ)
    (A : Set (OneBody ι)) (T W : OneBody ι) (v : ι → ℝ) (D : A)
    (hb : BddBelow (fibre (fun Q : A => Q.val.diag) (fun Q => (T * Q.val).trace) D.val.diag)) :
    let Ts := levy (fun Q : A => Q.val.diag) (fun Q => (T * Q.val).trace) D.val.diag
    let Fv := levy ρ u D.val.diag + v ⬝ᵥ D.val.diag
    Fv ≤ energy T W v (exactXC ρ u A T W) D ∧
      energy T W v (exactXC ρ u A T W) D - Fv = (T * D.val).trace - Ts := by
  have h := csInf_le hb (show (T * D.val).trace ∈ fibre _ _ _ from ⟨D, rfl, rfl⟩)
  dsimp only
  unfold energy exactXC levy
  constructor <;> linarith

/-- A noninteracting kinetic minimizer reproducing an interacting ground density is a
global KS minimizer among the interacting-representable trial matrices. -/
theorem ks_ground_density {S : Type*} (ρ : S → ι → ℝ) (u : S → ℝ) (A : Set (OneBody ι))
    (T W : OneBody ι) (v : ι → ℝ) (g : S) (D : A)
    (hg : ∀ s, u g + v ⬝ᵥ ρ g ≤ u s + v ⬝ᵥ ρ s) (hrepr : D.val.diag = ρ g)
    (hk : ∀ Q : A, Q.val.diag = D.val.diag → (T * D.val).trace ≤ (T * Q.val).trace)
    (hb : ∀ Q : A, BddBelow (fibre (fun B : A => B.val.diag) (fun B => (T * B.val).trace) Q.val.diag)) :
    energy T W v (exactXC ρ u A T W) D = u g + v ⬝ᵥ ρ g ∧
      ∀ Q : A, (∃ s, ρ s = Q.val.diag) →
        energy T W v (exactXC ρ u A T W) D ≤ energy T W v (exactXC ρ u A T W) Q := by
  obtain ⟨bound, eq⟩ := levy_ground ρ u (fun r => v ⬝ᵥ r) g hg
  have hf : IsLeast (fibre (fun Q : A => Q.val.diag) (fun Q => (T * Q.val).trace) D.val.diag)
      (T * D.val).trace := ⟨⟨D, rfl, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact hk Q hQ⟩
  have de := (ks_search_decomposition ρ u A T W v D (hb D)).2
  change _ - _ = _ - sInf _ at de
  rw [hf.csInf_eq, sub_self, sub_eq_zero, hrepr, eq] at de
  refine ⟨de, ?_⟩
  rintro Q ⟨s, hs⟩
  rw [de]
  exact (hs ▸ bound s).trans (ks_search_decomposition ρ u A T W v Q (hb Q)).1

/-- A density derivative represented by a multiplicative site potential. -/
def potential (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  (∑ i, v i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).toContinuousLinearMap

private theorem potential_apply (v r : ι → ℝ) : potential v r = v ⬝ᵥ r := by
  simp [potential, dotProduct]

private theorem dot_path {r s : ℝ → ι → ℝ} {a b : ι → ℝ} {t : ℝ}
    (hr : HasDerivAt r a t) (hs : HasDerivAt s b t) :
    HasDerivAt (fun x => r x ⬝ᵥ s x) (a ⬝ᵥ s t + r t ⬝ᵥ b) t := by
  simpa only [dotProduct, ← Finset.sum_add_distrib, Pi.mul_apply] using!
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hasDerivAt_pi.mp hr) i).mul
      ((hasDerivAt_pi.mp hs) i))

/-- The factor 1/2 disappears upon differentiating the symmetric Hartree quadratic form. -/
theorem hartree_derivative (W : OneBody ι) (hW : W.transpose = W) {r : ℝ → ι → ℝ}
    {a : ι → ℝ} {t : ℝ} (hr : HasDerivAt r a t) :
    HasDerivAt (fun x => hartree W (r x)) ((W *ᵥ r t) ⬝ᵥ a) t := by
  classical
  have hw := (W.toLin'.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hr)
  change HasDerivAt (fun x => W *ᵥ r x) (W *ᵥ a) t at hw
  have h := (dot_path hr hw).div_const 2
  change HasDerivAt _ ((_ + _) / 2) _ at h
  convert h using 1 <;> try rfl
  rw [Matrix.dotProduct_mulVec (r t), ← Matrix.mulVec_transpose, hW, dotProduct_comm a]
  ring

variable [DecidableEq ι]

def hamiltonian (T W : OneBody ι) (v w ρ : ι → ℝ) : OneBody ι :=
  T + diagonal (v + W *ᵥ ρ + w)

/-- The energy derivative is the trace pairing with the KS Hamiltonian. -/
theorem effective_potential (T W : OneBody ι) (v w : ι → ℝ) (xc : (ι → ℝ) → ℝ)
    (hW : W.transpose = W) {Q : ℝ → OneBody ι} {B : OneBody ι} {t : ℝ}
    (hq : HasDerivAt Q B t) (hx : HasFDerivAt xc (potential w) (Q t).diag) :
    HasDerivAt (fun x => energy T W v xc (Q x))
      ((hamiltonian T W v w (Q t).diag * B).trace) t := by
  have hd := (diagLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hq
  change HasDerivAt (fun x => (Q x).diag) B.diag t at hd
  have ht := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hq.const_mul T)
  have hv := (potential v).hasFDerivAt.comp_hasDerivAt t hd
  have h := ((ht.add hv).add (hartree_derivative W hW hd)).add (hx.comp_hasDerivAt t hd)
  simp only [Function.comp_def, potential_apply] at h
  convert h using 1 <;> try rfl
  simp [hamiltonian, add_mul, trace, diag, diagonal_mul, dotProduct,
    Finset.sum_add_distrib, add_assoc]
  rfl

/-- Local orbital minimality along rotations generated by real skew matrices. -/
def orbitalMinimum (E : OneBody ι → ℝ) (D : OneBody ι) : Prop :=
  ∀ A : OneBody ι, A.transpose = -A →
    IsLocalMin (fun t : ℝ => E (NormedSpace.exp (t • A) * D * NormedSpace.exp (t • (-A)))) 0

private theorem rotation_orthogonal (A : OneBody ι) (hA : A.transpose = -A) (t : ℝ) :
    let U := NormedSpace.exp (t • A)
    U * U.transpose = 1 ∧ U.transpose = NormedSpace.exp (t • (-A)) := by
  have ht : (NormedSpace.exp (t • A)).transpose = NormedSpace.exp (t • (-A)) := by
    rw [← Matrix.exp_transpose, transpose_smul, hA]
  refine ⟨?_, ht⟩
  rw [ht, smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_right]
  simp

/-- Varying the orbitals at fixed occupations forces the one-body density matrix to
commute with the self-consistent Hamiltonian. -/
theorem orbital_stationarity (T W D : OneBody ι) (v w : ι → ℝ) (xc : (ι → ℝ) → ℝ)
    (hT : T.transpose = T) (hW : W.transpose = W) (hD : D.transpose = D)
    (hx : HasFDerivAt xc (potential w) D.diag) (hm : orbitalMinimum (energy T W v xc) D) :
    Commute D (hamiltonian T W v w D.diag) := by
  let H := hamiltonian T W v w D.diag
  let C := D * H - H * D
  have hH : H.transpose = H := by simp [H, hamiltonian, hT]
  have hC : C.transpose = -C := by simp [C, transpose_mul, hD, hH]
  have test (A : OneBody ι) (hA : A.transpose = -A) : (C * A).trace = 0 := by
    let Q (x : ℝ) := NormedSpace.exp (x • A) * D * NormedSpace.exp (x • (-A))
    have q0 : Q 0 = D := by simp [Q]
    have d (B : OneBody ι) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      simpa using! hasDerivAt_exp_smul_const B (0 : ℝ)
    have hq : HasDerivAt Q (A * D - D * A) 0 := by
      simpa [Q, sub_eq_add_neg] using! ((d A).mul_const D).mul (d (-A))
    have dh := effective_potential T W v w xc hW hq (q0.symm ▸ hx)
    have dz := (hm A hA).hasDerivAt_eq_zero dh
    rw [q0] at dz
    change (H * (A * D - D * A)).trace = 0 at dz
    rw [mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_cycle H A D, ← Matrix.mul_assoc] at dz
    simpa [C, sub_mul, trace_sub] using dz
  change D * H = H * D
  apply sub_eq_zero.mp
  change C = 0
  ext i j
  let A : OneBody ι := single j i 1 - single i j 1
  have ht := test A (by simp [A, transpose_single])
  have hs := congrArg (fun M : OneBody ι => M j i) hC
  change C i j = -C j i at hs
  simp [A, mul_sub, trace_sub, trace_mul_single] at ht
  change C i j = 0
  linarith

/-- The joint occupation/energy eigenspaces span the orbital space, including repeated
occupations. Their vectors solve the canonical KS orbital equations. -/
theorem kohn_sham_equations (T W D : OneBody ι) (v w : ι → ℝ) (xc : (ι → ℝ) → ℝ)
    (hT : T.transpose = T) (hW : W.transpose = W) (hD : D.transpose = D)
    (hx : HasFDerivAt xc (potential w) D.diag) (hm : orbitalMinimum (energy T W v xc) D) :
    (⨆ n : ℝ, ⨆ ε : ℝ, Module.End.eigenspace D.toEuclideanLin n ⊓
      Module.End.eigenspace (hamiltonian T W v w D.diag).toEuclideanLin ε) = ⊤ := by
  let H := hamiltonian T W v w D.diag
  have hc := orbital_stationarity T W D v w xc hT hW hD hx hm
  have hd : D.IsHermitian := by simpa [Matrix.IsHermitian] using hD
  have hh : H.IsHermitian := by simp [H, hamiltonian, Matrix.IsHermitian, hT]
  apply LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hd) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hh)
  change Commute D.toEuclideanLin H.toEuclideanLin
  ext x i
  change (D *ᵥ (H *ᵥ _)) i = (H *ᵥ (D *ᵥ _)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc.eq]

/-- A frozen normalized orbital with variable occupation on top of the other orbitals. -/
def occupied (B : OneBody ι) (φ : ι → ℝ) (n : ℝ) : OneBody ι :=
  B + n • vecMulVec φ φ

/-- The explicit occupation derivative is the KS expectation of the normalized orbital. -/
theorem occupation_variation (T W B : OneBody ι) (v w φ : ι → ℝ) (xc : (ι → ℝ) → ℝ)
    (n : ℝ) (hW : W.transpose = W) (hx : HasFDerivAt xc (potential w) (occupied B φ n).diag) :
    HasDerivAt (fun s => energy T W v xc (occupied B φ s))
      (φ ⬝ᵥ (hamiltonian T W v w (occupied B φ n).diag) *ᵥ φ) n := by
  have hq : HasDerivAt (occupied B φ) (vecMulVec φ φ) n := by
    have h := ((hasDerivAt_id n).smul_const (vecMulVec φ φ)).const_add B
    simpa only [one_smul] using! h
  simpa only [mul_vecMulVec, trace_vecMulVec, dotProduct_comm _ φ] using
    effective_potential T W v w xc hW hq hx

/-- Envelope form of Janak's theorem. The optimized value touches the frozen-orbital
trial from below. Its derivative follows by Fermat's theorem on the difference. -/
theorem janak (T W B : OneBody ι) (v w φ : ι → ℝ) (xc : (ι → ℝ) → ℝ) (E : ℝ → ℝ)
    (n ε : ℝ) (hn : n ∈ Ioo 0 1) (hW : W.transpose = W)
    (hx : HasFDerivAt xc (potential w) (occupied B φ n).diag) (hφ : φ ⬝ᵥ φ = 1)
    (he : (hamiltonian T W v w (occupied B φ n).diag) *ᵥ φ = ε • φ)
    (hE : DifferentiableAt ℝ E n) (htouch : E n = energy T W v xc (occupied B φ n))
    (htrial : ∀ s ∈ Ioo 0 1, E s ≤ energy T W v xc (occupied B φ s)) :
    HasDerivAt E ε n := by
  have hf := occupation_variation T W B v w φ xc n hW hx
  rw [he, dotProduct_smul, hφ, smul_eq_mul, mul_one] at hf
  have hm : IsLocalMin (fun s => energy T W v xc (occupied B φ s) - E s) n := by
    filter_upwards [isOpen_Ioo.mem_nhds hn] with s hs
    change energy T W v xc (occupied B φ n) - E n ≤ _
    rw [← htouch, sub_self]
    exact sub_nonneg.mpr (htrial s hs)
  have hs := hm.hasDerivAt_eq_zero (hf.sub hE.hasDerivAt)
  exact (sub_eq_zero.mp hs) ▸ hE.hasDerivAt

/-- Convex fractional-occupation energy lies below its endpoint chord. Endpoint
one-sided orbital derivatives bound the ionization/addition secant from either side. -/
theorem fractional_convex_bounds (E : ℝ → ℝ) (ε₀ ε₁ t : ℝ) (ht : t ∈ Icc 0 1)
    (hc : ConvexOn ℝ (Icc 0 1) E)
    (hl : HasDerivWithinAt E ε₀ (Icc 0 1) 0) (hr : HasDerivWithinAt E ε₁ (Icc 0 1) 1) :
    E t ≤ (1 - t) * E 0 + t * E 1 ∧ ε₀ ≤ E 1 - E 0 ∧ E 1 - E 0 ≤ ε₁ := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [smul_eq_mul] using hc.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · simpa [slope_def_field] using hc.le_slope_of_hasDerivWithinAt h0 h1 zero_lt_one hl
  · simpa [slope_def_field] using hc.slope_le_of_hasDerivWithinAt h0 h1 zero_lt_one hr

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A pair of adjacent particle sectors on the lower convex hull of the integer energies. -/
structure SectorPair (κ : Type*) where
  count : κ → ℕ
  level : κ → ℝ
  lo : κ
  hi : κ
  adjacent : count hi = count lo + 1
  supporting : ∀ k, level lo + ((count k : ℝ) - count lo) * (level hi - level lo) ≤ level k

/-- The ensemble search allows every probability distribution with the prescribed mean. -/
def ensemble (P : SectorPair κ) (t : ℝ) : ℝ :=
  sInf {e | ∃ p : κ → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    (∑ k, p k * P.count k) = (P.count P.lo : ℝ) + t ∧ (∑ k, p k * P.level k) = e}

/-- The supporting line bounds every feasible mixture. Mixing its two contact sectors
attains the bound for every fractional particle number between them. -/
theorem ensemble_segment (P : SectorPair κ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ensemble P t = P.level P.lo + t * (P.level P.hi - P.level P.lo) := by
  let a := P.level P.lo
  let d := P.level P.hi - P.level P.lo
  let N : ℝ := P.count P.lo
  apply IsLeast.csInf_eq
  constructor
  · let p (k : κ) : ℝ := (if P.lo = k then 1-t else 0) + (if P.hi = k then t else 0)
    have mix (f : κ → ℝ) : (∑ k, p k * f k) = (1-t) * f P.lo + t * f P.hi := by
      simp [p, add_mul, ite_mul, Finset.sum_add_distrib]
    refine ⟨p, fun k => add_nonneg (by split <;> linarith [ht.2]) (by split <;> linarith [ht.1]),
      ?_, ?_, ?_⟩
    · simpa using mix (fun _ => 1)
    · rw [mix, P.adjacent, Nat.cast_add, Nat.cast_one]
      ring
    · rw [mix]
      ring
  · rintro _ ⟨p, hp, hsum, hN, rfl⟩
    have low := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (P.supporting k) (hp k)
    change a + t * d ≤ _
    calc
      a + t * d = (∑ k, p k) * a + ((∑ k, p k * P.count k) - (∑ k, p k) * N) * d := by
        rw [hsum, hN]; dsimp [N]; ring
      _ = ∑ k, p k * (a + ((P.count k : ℝ) - N) * d) := by
        simp only [Finset.sum_mul, sub_mul, mul_add, mul_sub, ← mul_assoc,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ ≤ _ := low

private theorem segment_derivative (P : SectorPair κ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (ensemble P) (P.level P.hi - P.level P.lo) t := by
  have h := (((hasDerivAt_id t).mul_const (P.level P.hi - P.level P.lo)).const_add (P.level P.lo))
  apply (show HasDerivAt (fun s => P.level P.lo + s * (P.level P.hi - P.level P.lo)) _ t by
    simpa using! h).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact ensemble_segment P ⟨hs.1.le, hs.2.le⟩

/-- Explicitly supplied fractional-occupation frontier branch whose sector energies
are attained and bounded by frozen-orbital trials. The supplied active orbital `orbital t`
is an eigenstate of the branch KS matrix orthogonal to the supplied core projector `background t`
(global spectral ordering of occupied and virtual subspaces is not enforced by this record).
The background, orbital and XC derivative may all relax with occupation. -/
structure FrontierBranch (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : SectorPair κ) (ε : ℝ → ℝ) where
  kinetic : OneBody ι
  interaction : OneBody ι
  external : ι → ℝ
  xc : (ι → ℝ) → ℝ
  symmetric : interaction.transpose = interaction
  background : ℝ → OneBody ι
  orbital : ℝ → ι → ℝ
  xcPotential : ℝ → ι → ℝ
  minimizing : ∀ t ∈ Ioo (0 : ℝ) 1,
    let B := background t
    let φ := orbital t
    let w := xcPotential t
    B.transpose = B ∧ B * B = B ∧ B.trace = (P.count P.lo : ℝ) ∧
    φ ⬝ᵥ φ = 1 ∧ B *ᵥ φ = 0 ∧
    HasFDerivAt xc (potential w) (occupied B φ t).diag ∧
    (hamiltonian kinetic interaction external w (occupied B φ t).diag) *ᵥ φ = ε t • φ ∧
    ensemble P t = energy kinetic interaction external xc (occupied B φ t) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ensemble P s ≤ energy kinetic interaction external xc (occupied B φ s)

def FrontierBranch.ksMatrix {P : SectorPair κ} {ε : ℝ → ℝ}
    (F : FrontierBranch ι κ P ε) (t : ℝ) : OneBody ι :=
  hamiltonian F.kinetic F.interaction F.external (F.xcPotential t)
    (occupied (F.background t) (F.orbital t) t).diag

private theorem frontier_derivative {P : SectorPair κ} {ε : ℝ → ℝ}
    (F : FrontierBranch ι κ P ε) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (ensemble P) (ε t) t := by
  obtain ⟨_, _, _, hφ, _, hx, he, ha, hb⟩ := F.minimizing t ht
  exact janak F.kinetic F.interaction _ F.external _ _ F.xc _ t _ ht F.symmetric hx hφ he
    (segment_derivative P ht).differentiableAt ha hb

/-- For an explicitly supplied `FrontierBranch` on the removal segment, the integer left
limit of its supplied active eigenvalue equals minus the ionization energy in the potential
reference used for that branch's orbital energies. -/
theorem homo_ionization (P : SectorPair κ) (ε : ℝ → ℝ) (HOMO : ℝ)
    (branch : FrontierBranch ι κ P ε)
    (hend : Tendsto ε (𝓝[<] 1) (𝓝 HOMO)) :
    HOMO = -(P.level P.lo - P.level P.hi) := by
  have heq : ε =ᶠ[𝓝[<] 1] fun _ => P.level P.hi - P.level P.lo := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (frontier_derivative branch ht).unique (segment_derivative P ht)
  have h := tendsto_nhds_unique hend (tendsto_const_nhds.congr' heq.symm)
  linarith

/-- A spatially uniform potential jump shifts every KS eigenvalue by the same amount. -/
theorem potential_jump (H : OneBody ι) (φ : ι → ℝ) (ε Δ : ℝ) (he : H *ᵥ φ = ε • φ) :
    (H + diagonal (fun _ => Δ)) *ᵥ φ = (ε + Δ) • φ := by
  ext i
  simp [add_mulVec, he, add_mul]

omit [DecidableEq ι] in
private theorem eigenvalue_limit {l : Filter ℝ} [l.NeBot] {A : ℝ → OneBody ι} {H : OneBody ι}
    {u : ℝ → ι → ℝ} {φ : ι → ℝ} {e : ℝ → ℝ} {ε : ℝ}
    (hA : Tendsto A l (𝓝 H)) (hu : Tendsto u l (𝓝 φ)) (he : Tendsto e l (𝓝 ε))
    (h : ∀ᶠ t in l, A t *ᵥ u t = e t • u t) : H *ᵥ φ = ε • φ := by
  have hv : Continuous (fun p : OneBody ι × (ι → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hm : Tendsto (fun t => A t *ᵥ u t) l (𝓝 (H *ᵥ φ)) :=
    (hv.tendsto (H, φ)).comp (hA.prodMk_nhds hu)
  exact tendsto_nhds_unique hm ((he.smul hu).congr' (h.mono fun _ ht => ht.symm))

/-- For explicitly supplied left and right `FrontierBranch`es meeting at an integer particle
number, together with a limiting target eigenpair `(φ, LUMO)` of the left-limit KS matrix `H`
and a spatially uniform limiting KS matrix jump `diagonal (fun _ => Δ)`, the fundamental gap
equals `LUMO - HOMO + Δ`, strictly exceeding `LUMO - HOMO` iff `0 < Δ` (global occupied/virtual
spectral ordering and shared kinetic/interaction/XC data across branches are external to the
theorem statement). -/
theorem fundamental_gap (L R : SectorPair κ)
    (hjoin : (L.count L.hi, L.level L.hi) = (R.count R.lo, R.level R.lo))
    (left right : ℝ → ℝ) (HOMO LUMO Δ : ℝ) (H : OneBody ι) (φ : ι → ℝ)
    (hφ : φ ⬝ᵥ φ = 1) (hL : H *ᵥ φ = LUMO • φ)
    (jl : FrontierBranch ι κ L left)
    (jr : FrontierBranch ι κ R right)
    (hl : Tendsto left (𝓝[<] 1) (𝓝 HOMO))
    (hminus : Tendsto (fun t => jl.ksMatrix (1-t)) (𝓝[>] 0) (𝓝 H))
    (hjump : Tendsto (fun t => jr.ksMatrix t - jl.ksMatrix (1-t)) (𝓝[>] 0)
      (𝓝 (diagonal (fun _ => Δ))))
    (horb : Tendsto jr.orbital (𝓝[>] 0) (𝓝 φ)) :
    let gap := R.level R.hi + L.level L.lo - 2 * L.level L.hi
    gap = LUMO - HOMO + Δ ∧ (LUMO - HOMO < gap ↔ 0 < Δ) := by
  have heq : right =ᶠ[𝓝[>] 0] fun _ => R.level R.hi - R.level R.lo := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (frontier_derivative jr ht).unique (segment_derivative R ht)
  let ε := R.level R.hi - R.level R.lo
  have hr : Tendsto right (𝓝[>] 0) (𝓝 ε) := tendsto_const_nhds.congr' heq.symm
  have hplus : Tendsto jr.ksMatrix (𝓝[>] 0) (𝓝 (H + diagonal (fun _ => Δ))) := by
    rw [add_comm]
    exact (hjump.add hminus).congr' (Eventually.of_forall fun t => sub_add_cancel _ _)
  have hR : (H + diagonal (fun _ => Δ)) *ᵥ φ = ε • φ := by
    apply eigenvalue_limit hplus horb hr
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨_, _, _, _, _, _, he, _, _⟩ := jr.minimizing t ht
    exact he
  have hm := homo_ionization L left HOMO jl hl
  have hs := congrArg (dotProduct φ) (hR.symm.trans (potential_jump H φ LUMO Δ hL))
  simp only [dotProduct_smul, hφ, smul_eq_mul, mul_one] at hs
  dsimp [ε] at hs
  have hE : L.level L.hi = R.level R.lo := congrArg Prod.snd hjoin
  dsimp only
  constructor
  · linarith only [hE, hm, hs]
  · constructor <;> intro h <;> linarith only [hE, hm, hs, h]

/-- A fractional canonical orbital with a simple occupation. The background has zero
occupation in that orbital. The trial bound compares the relaxed value with *every*
orthogonal rotation of the frozen trial. No eigenvalue or energy derivative is specified. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] [DecidableEq ι] where
  kinetic : OneBody ι
  interaction : OneBody ι
  background : OneBody ι
  external : ι → ℝ
  xc : (ι → ℝ) → ℝ
  xcPotential : ι → ℝ
  orbital : ι → ℝ
  occupation : ℝ
  relaxed : ℝ → ℝ
  interior : occupation ∈ Ioo 0 1
  normalized : orbital ⬝ᵥ orbital = 1
  kinetic_symm : kinetic.transpose = kinetic
  interaction_symm : interaction.transpose = interaction
  background_symm : background.transpose = background
  other_orbitals : background *ᵥ orbital = 0
  simple : ∀ y, (occupied background orbital occupation) *ᵥ y = occupation • y →
    ∃ c : ℝ, y = c • orbital
  xc_derivative : HasFDerivAt xc (potential xcPotential) (occupied background orbital occupation).diag
  differentiable : DifferentiableAt ℝ relaxed occupation
  attained : relaxed occupation = energy kinetic interaction external xc (occupied background orbital occupation)
  trial : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ U : OneBody ι, U.transpose * U = 1 →
    relaxed s ≤ energy kinetic interaction external xc (U * occupied background orbital s * U.transpose)

/-- The same eigenvalue is obtained from orbital rotation and occupation differentiation. -/
theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    ∃ ε : ℝ, (hamiltonian M.kinetic M.interaction M.external M.xcPotential
      (occupied M.background M.orbital M.occupation).diag) *ᵥ M.orbital = ε • M.orbital ∧
      HasDerivAt M.relaxed ε M.occupation := by
  let D := occupied M.background M.orbital M.occupation
  let H := hamiltonian M.kinetic M.interaction M.external M.xcPotential D.diag
  have hD : D.transpose = D := by
    simp [D, occupied, transpose_vecMulVec, M.background_symm]
  have hm : orbitalMinimum (energy M.kinetic M.interaction M.external M.xc) D := by
    intro A hA
    apply Filter.Eventually.of_forall
    intro t
    obtain ⟨hu, ht⟩ := rotation_orthogonal A hA t
    have h := M.trial M.occupation M.interior _ (mul_eq_one_comm.mp hu)
    rw [ht] at h
    simpa [← M.attained, D] using! h
  have hc := orbital_stationarity M.kinetic M.interaction D M.external M.xcPotential M.xc
    M.kinetic_symm M.interaction_symm hD M.xc_derivative hm
  have hd : D *ᵥ M.orbital = M.occupation • M.orbital := by
    simp [D, occupied, add_mulVec, smul_mulVec, M.other_orbitals, vecMulVec_mulVec,
      M.normalized]
  have hvec : D *ᵥ (H *ᵥ M.orbital) = M.occupation • (H *ᵥ M.orbital) := by
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hd, mulVec_smul]
  obtain ⟨ε, he⟩ := M.simple _ hvec
  refine ⟨ε, he, janak _ _ _ _ _ _ _ _ _ _ M.interior M.interaction_symm M.xc_derivative
    M.normalized he M.differentiable M.attained ?_⟩
  intro s hs
  simpa using M.trial s hs 1 (by simp)

/-- A two-site, two-level Hamiltonian with a half-occupied lower orbital. Rotating its
projector toward the higher site costs energy, and the relaxed derivative is nonzero. -/
theorem model_exists : ∃ M : ModelAssumptions (Fin 2),
    M.occupation = 1/2 ∧ M.kinetic 0 0 < M.kinetic 1 1 ∧
    HasDerivAt M.relaxed 1 M.occupation := by
  let φ : Fin 2 → ℝ := ![1, 0]
  let T : OneBody (Fin 2) := diagonal ![1, 3]
  have proj (s : ℝ) : occupied 0 φ s = diagonal ![s, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [occupied, vecMulVec, φ, Matrix.diagonal]
  have eval (Q : OneBody (Fin 2)) : energy T 0 0 (fun _ => 0) Q = Q 0 0 + 3 * Q 1 1 := by
    simp [energy, T, hartree, trace, diag, diagonal_mul, Fin.sum_univ_two]
  let M : ModelAssumptions (Fin 2) := {
    kinetic := T, interaction := 0, external := 0, background := 0, xc := fun _ => 0,
    xcPotential := 0, orbital := φ, occupation := 1/2, relaxed := id,
    interior := ⟨by norm_num, by norm_num⟩,
    normalized := by simp [φ, dotProduct, Fin.sum_univ_two],
    kinetic_symm := by simp [T], interaction_symm := by simp, background_symm := by simp,
    other_orbitals := by simp,
    simple := by
      intro y hy
      rw [proj] at hy
      have h := congrFun hy 1
      simp [mulVec_diagonal] at h
      refine ⟨y 0, ?_⟩
      ext i
      fin_cases i <;> simp [φ]
      linarith,
    xc_derivative := by
      simpa [potential] using (hasFDerivAt_const (F := ℝ) (0 : ℝ) (occupied 0 φ (1/2)).diag),
    differentiable := differentiableAt_id,
    attained := by simp [eval, proj],
    trial := by
      intro s hs U hU
      have col := congrArg (fun Q : OneBody (Fin 2) => Q 0 0) hU
      simp [Matrix.mul_apply, Fin.sum_univ_two] at col
      rw [eval, proj]
      simp [Matrix.mul_apply, Fin.sum_univ_two, id_eq]
      nlinarith [mul_nonneg hs.1.le (sq_nonneg (U 1 0)),
        congrArg (fun z : ℝ => s*z) col] }
  refine ⟨M, rfl, ?_, hasDerivAt_id _⟩
  change (diagonal (![1,3] : Fin 2 → ℝ)) 0 0 < (diagonal (![1,3] : Fin 2 → ℝ)) 1 1
  norm_num

end FormalChem.ComputationalChemistry.KohnShamDensityFunctional
