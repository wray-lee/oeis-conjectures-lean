import Proofs.LehmerChar_Except

/-!
# Exceptional points at length seven

Kernel evaluations for mask `001` and the resulting non-homomesy statements.
They are kept apart from `LehmerChar_Except` so that the general lemmas there
rebuild without repeating the evaluations.
-/

set_option Elab.async false

namespace LehmerCharExcept

open LehmerHomomesy

/-- Orbit sums at `n = 7`, mask `001`: codes `[0,0,0,0,0,0,0]` and
`[0,1,0,0,0,0,0]` (period `420`). -/
theorem n7_q6_zero : orbitOccSum 7 420 false false true 6 (zeroCode 7) = 330 := by
  decide +kernel

theorem n7_q6_unit : orbitOccSum 7 420 false false true 6 (unitCode 7 1) = 458 := by
  decide +kernel

theorem n7_q9_zero : orbitOccSum 7 420 false false true 9 (zeroCode 7) = 449 := by
  decide +kernel

theorem n7_q9_unit : orbitOccSum 7 420 false false true 9 (unitCode 7 1) = 423 := by
  decide +kernel

theorem n7_q14_zero : orbitOccSum 7 420 false false true 14 (zeroCode 7) = 449 := by
  decide +kernel

theorem n7_q14_unit : orbitOccSum 7 420 false false true 14 (unitCode 7 1) = 305 := by
  decide +kernel

theorem n7_q17_zero : orbitOccSum 7 420 false false true 17 (zeroCode 7) = 330 := by
  decide +kernel

theorem n7_q17_unit : orbitOccSum 7 420 false false true 17 (unitCode 7 1) = 298 := by
  decide +kernel

/-- The four `n = 7`, mask-`001` exceptions: patterns `2134, 2341, 3214, 3421`
(indices `6, 9, 14, 17`) are not homomesic. -/
theorem except7_q6 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 7) =>
    (occGen (pat4 6) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 330) (s₂ := 458) false false true 6 (codeZero 7) (codeUnit 7 1 (by omega))
    orbitPeriod_seven (by decide)
    (by rw [codeList_codeZero]; exact n7_q6_zero)
    (by rw [codeList_codeUnit]; exact n7_q6_unit)

theorem except7_q9 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 7) =>
    (occGen (pat4 9) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 449) (s₂ := 423) false false true 9 (codeZero 7) (codeUnit 7 1 (by omega))
    orbitPeriod_seven (by decide)
    (by rw [codeList_codeZero]; exact n7_q9_zero)
    (by rw [codeList_codeUnit]; exact n7_q9_unit)

theorem except7_q14 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 7) =>
    (occGen (pat4 14) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 449) (s₂ := 305) false false true 14 (codeZero 7) (codeUnit 7 1 (by omega))
    orbitPeriod_seven (by decide)
    (by rw [codeList_codeZero]; exact n7_q14_zero)
    (by rw [codeList_codeUnit]; exact n7_q14_unit)

theorem except7_q17 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 7) =>
    (occGen (pat4 17) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 330) (s₂ := 298) false false true 17 (codeZero 7) (codeUnit 7 1 (by omega))
    orbitPeriod_seven (by decide)
    (by rw [codeList_codeZero]; exact n7_q17_zero)
    (by rw [codeList_codeUnit]; exact n7_q17_unit)

end LehmerCharExcept
