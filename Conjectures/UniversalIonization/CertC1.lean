import Conjectures.UniversalIonization.SecantConcavity
import Conjectures.UniversalIonization.CosineSOSCore

namespace Conjectures.UniversalIonization.CertC1

open SecantConcavity CosineSOSCore

def certC1 : CosCert where
  bExp := 2
  kn := 91
  kd := 100
  m2 := 4
  terms := [
    ⟨27, 1000, 111, 20⟩]

def nodesC1 : List (Int × Int) :=
  [(0, 1), (1, 8), (3, 16), (7, 32), (1, 4), (9, 32), (5, 16),
   (11, 32), (3, 8), (7, 16), (1, 2), (9, 16), (5, 8), (11, 16),
   (3, 4), (13, 16), (27, 32), (7, 8), (29, 32), (15, 16), (31, 32),
   (1, 1), (17, 16), (9, 8), (5, 4), (3, 2), (2, 1), (5, 2),
   (3, 1)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check_C1_s3_m1 : checkLeaves certC1 nodesC1 = true := by
  decide +kernel

theorem cert_c1_nonneg :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 (91 / 100) (certTermsReal certC1) u := by
  apply certH_nonneg_of_checkLeaves certC1 nodesC1 check_C1_s3_m1 <;>
    norm_num [certTermsReal, certC1, List.map, List.sum_cons]

theorem betaRad_s3_ge_c1 : (91 / 100 : ℝ) ≤ betaRad 3 := by
  apply betaRad_ge_of_cert_s3 (by norm_num) ?_ cert_c1_nonneg
  norm_num [certTermsReal, certC1, List.map, List.mem_cons, forall_eq_or_imp]

end Conjectures.UniversalIonization.CertC1
