import Proofs.LehmerChar_Except9Q1Z
import Proofs.LehmerChar_Except9Q1U
import Proofs.LehmerChar_Except9Q2Z
import Proofs.LehmerChar_Except9Q2U
import Proofs.LehmerChar_Except9Q7Z
import Proofs.LehmerChar_Except9Q7U
import Proofs.LehmerChar_Except9Q16Z
import Proofs.LehmerChar_Except9Q16U
import Proofs.LehmerChar_Except9Q21Z
import Proofs.LehmerChar_Except9Q21U
import Proofs.LehmerChar_Except9Q22Z
import Proofs.LehmerChar_Except9Q22U

/-!
The six exceptional patterns at `n = 9`, mask `001`: `1243, 1324, 2143, 3412,
4231, 4312`. The orbit sums are in `LehmerChar_Except9Q*`.
-/

namespace LehmerCharExcept

open LehmerHomomesy

theorem except9_q1 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 1) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 4897) (s₂ := 4896) false false true 1 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q1_zero)
    (by rw [codeList_codeUnit]; exact n9_q1_unit)

theorem except9_q2 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 2) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 5815) (s₂ := 5462) false false true 2 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q2_zero)
    (by rw [codeList_codeUnit]; exact n9_q2_unit)

theorem except9_q7 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 7) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 5297) (s₂ := 5237) false false true 7 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q7_zero)
    (by rw [codeList_codeUnit]; exact n9_q7_unit)

theorem except9_q16 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 16) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 5297) (s₂ := 5353) false false true 16 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q16_zero)
    (by rw [codeList_codeUnit]; exact n9_q16_unit)

theorem except9_q21 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 21) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 5815) (s₂ := 5691) false false true 21 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q21_zero)
    (by rw [codeList_codeUnit]; exact n9_q21_unit)

theorem except9_q22 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 9) =>
    (occGen (pat4 22) (adjOf false false true) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 4897) (s₂ := 4770) false false true 22 (codeZero 9) (codeUnit 9 0 (by omega))
    orbitPeriod_nine (by decide)
    (by rw [codeList_codeZero]; exact n9_q22_zero)
    (by rw [codeList_codeUnit]; exact n9_q22_unit)
end LehmerCharExcept
