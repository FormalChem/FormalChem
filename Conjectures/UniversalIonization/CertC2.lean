import Conjectures.UniversalIonization.SecantConcavity
import Conjectures.UniversalIonization.CosineSOSCore

namespace Conjectures.UniversalIonization.CertC2

open SecantConcavity CosineSOSCore

def certC2 : CosCert where
  bExp := 2
  kn := 2297
  kd := 2500
  m2 := 8
  terms := [
    ⟨367, 10000, 131, 25⟩,
    ⟨3, 250, 193, 20⟩,
    ⟨1, 625, 269, 20⟩,
    ⟨9, 2500, 731, 50⟩,
    ⟨21, 10000, 97, 5⟩,
    ⟨1, 1000, 2373, 100⟩]

def nodesC2 : List (Int × Int) :=
  [(0, 1), (1, 16), (5, 64), (3, 32), (7, 64), (1, 8), (9, 64),
   (5, 32), (11, 64), (3, 16), (13, 64), (7, 32), (15, 64), (1, 4),
   (17, 64), (35, 128), (9, 32), (37, 128), (19, 64), (39, 128), (5, 16),
   (41, 128), (21, 64), (11, 32), (23, 64), (3, 8), (25, 64), (13, 32),
   (7, 16), (15, 32), (31, 64), (1, 2), (33, 64), (17, 32), (35, 64),
   (9, 16), (37, 64), (19, 32), (39, 64), (5, 8), (21, 32), (11, 16),
   (23, 32), (3, 4), (49, 64), (25, 32), (51, 64), (13, 16), (53, 64),
   (27, 32), (55, 64), (7, 8), (57, 64), (29, 32), (59, 64), (15, 16),
   (61, 64), (31, 32), (63, 64), (1, 1), (65, 64), (33, 32), (17, 16),
   (35, 32), (9, 8), (37, 32), (75, 64), (19, 16), (77, 64), (39, 32),
   (79, 64), (5, 4), (41, 32), (21, 16), (11, 8), (3, 2), (7, 4),
   (2, 1), (5, 2), (3, 1)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check_C2_s3_m6 : checkLeaves certC2 nodesC2 = true := by
  decide +kernel

theorem cert_c2_nonneg :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 2 (2297 / 2500) (certTermsReal certC2) u := by
  apply certH_nonneg_of_checkLeaves certC2 nodesC2 check_C2_s3_m6 <;>
    norm_num [certTermsReal, certC2, List.map, List.sum_cons]

theorem betaRad_s3_ge_c2 : (2297 / 2500 : ℝ) ≤ betaRad 3 := by
  apply betaRad_ge_of_cert_s3 (by norm_num) ?_ cert_c2_nonneg
  norm_num [certTermsReal, certC2, List.map, List.mem_cons, forall_eq_or_imp]

end Conjectures.UniversalIonization.CertC2
