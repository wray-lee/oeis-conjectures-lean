import Proofs.LehmerHomomesy_Barred
import Proofs.LehmerHomomesy_Obstruction4

/-!
Homomesic permutation patterns under Lehmer code rotation (Problem 4.36 of Elder,
Lafreniere, McNicholas, Striker, and Welch, Math. Comp. 93 (2024), 921-976).

This module collects the results and records small concrete values showing that the
statistics and the action are not degenerate.
-/

namespace LehmerHomomesy

/-- The identity of length five has ten increasing triples. -/
theorem occClassical_identity : occClassical pat123 (1 : Equiv.Perm (Fin 5)) = 10 := by
  rw [show pat123 = pat3 0 from rfl, ← countClassical3_getD_eq_occClassical]
  decide

/-- The identity of length five has no decreasing triple. -/
theorem occClassical_identity_zero : occClassical pat321 (1 : Equiv.Perm (Fin 5)) = 0 := by
  rw [show pat321 = pat3 5 from rfl, ← countClassical3_getD_eq_occClassical]
  decide

/-- Every rotation orbit in `S_6` has `60` of the `720` permutations. -/
theorem orbit_six_card (σ : Equiv.Perm (Fin 6)) : (orbitFinset σ).card = 60 :=
  (orbitFinset_card σ).trans orbitPeriod_six

end LehmerHomomesy
