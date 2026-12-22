import Proofs.LehmerChar_Except

/-!
Orbit sums at `n = 8`, mask `100` (patterns `2134, 2143, 3412, 3421`),
computed in blocks of 60 orbit steps so each `decide +kernel` stays
under the 5 GB cap. Codes are `[0,0,0,0,0,0,0,0]` and
`[1,0,0,0,0,0,0,0]` (period `840 = 14 * 60`).
`set_option Elab.async false` is used on the assembled sums.
-/

set_option Elab.async false

namespace LehmerCharExcept

open LehmerHomomesy

theorem n8_q6_zero_blk0 : orbitOccSum 8 60 true false false 6 (zeroCode 8) = 71 := by
  decide +kernel

theorem n8_q6_zero_blk1 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (zeroCode 8)) = 78 := by
  decide +kernel

theorem n8_q6_zero_blk2 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (zeroCode 8))) = 85 := by
  decide +kernel

theorem n8_q6_zero_blk3 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))) = 75 := by
  decide +kernel

theorem n8_q6_zero_blk4 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))) = 92 := by
  decide +kernel

theorem n8_q6_zero_blk5 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))) = 73 := by
  decide +kernel

theorem n8_q6_zero_blk6 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))) = 95 := by
  decide +kernel

theorem n8_q6_zero_blk7 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))) = 75 := by
  decide +kernel

theorem n8_q6_zero_blk8 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))) = 65 := by
  decide +kernel

theorem n8_q6_zero_blk9 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))) = 92 := by
  decide +kernel

theorem n8_q6_zero_blk10 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))) = 70 := by
  decide +kernel

theorem n8_q6_zero_blk11 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))) = 93 := by
  decide +kernel

theorem n8_q6_zero_blk12 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))))) = 89 := by
  decide +kernel

theorem n8_q6_zero_blk13 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))))) = 90 := by
  decide +kernel

theorem n8_q6_unit_blk0 : orbitOccSum 8 60 true false false 6 (unitCode 8 0) = 116 := by
  decide +kernel

theorem n8_q6_unit_blk1 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (unitCode 8 0)) = 74 := by
  decide +kernel

theorem n8_q6_unit_blk2 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (unitCode 8 0))) = 99 := by
  decide +kernel

theorem n8_q6_unit_blk3 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))) = 78 := by
  decide +kernel

theorem n8_q6_unit_blk4 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))) = 95 := by
  decide +kernel

theorem n8_q6_unit_blk5 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))) = 89 := by
  decide +kernel

theorem n8_q6_unit_blk6 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))) = 95 := by
  decide +kernel

theorem n8_q6_unit_blk7 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))) = 78 := by
  decide +kernel

theorem n8_q6_unit_blk8 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))) = 81 := by
  decide +kernel

theorem n8_q6_unit_blk9 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))) = 106 := by
  decide +kernel

theorem n8_q6_unit_blk10 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))) = 77 := by
  decide +kernel

theorem n8_q6_unit_blk11 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))) = 103 := by
  decide +kernel

theorem n8_q6_unit_blk12 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))))) = 96 := by
  decide +kernel

theorem n8_q6_unit_blk13 : orbitOccSum 8 60 true false false 6 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))))) = 89 := by
  decide +kernel

set_option Elab.async false in
theorem n8_q6_zero : orbitOccSum 8 840 true false false 6 (zeroCode 8) = 1143 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 6 c =
        orbitOccSum 8 a true false false 6 c + orbitOccSum 8 b true false false 6 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q6_zero_blk0, n8_q6_zero_blk1, n8_q6_zero_blk2, n8_q6_zero_blk3,
    n8_q6_zero_blk4, n8_q6_zero_blk5, n8_q6_zero_blk6, n8_q6_zero_blk7,
    n8_q6_zero_blk8, n8_q6_zero_blk9, n8_q6_zero_blk10, n8_q6_zero_blk11,
    n8_q6_zero_blk12, n8_q6_zero_blk13]

set_option Elab.async false in
theorem n8_q6_unit : orbitOccSum 8 840 true false false 6 (unitCode 8 0) = 1276 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 6 c =
        orbitOccSum 8 a true false false 6 c + orbitOccSum 8 b true false false 6 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q6_unit_blk0, n8_q6_unit_blk1, n8_q6_unit_blk2, n8_q6_unit_blk3,
    n8_q6_unit_blk4, n8_q6_unit_blk5, n8_q6_unit_blk6, n8_q6_unit_blk7,
    n8_q6_unit_blk8, n8_q6_unit_blk9, n8_q6_unit_blk10, n8_q6_unit_blk11,
    n8_q6_unit_blk12, n8_q6_unit_blk13]

theorem n8_q7_zero_blk0 : orbitOccSum 8 60 true false false 7 (zeroCode 8) = 84 := by
  decide +kernel

theorem n8_q7_zero_blk1 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (zeroCode 8)) = 92 := by
  decide +kernel

theorem n8_q7_zero_blk2 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (zeroCode 8))) = 90 := by
  decide +kernel

theorem n8_q7_zero_blk3 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))) = 85 := by
  decide +kernel

theorem n8_q7_zero_blk4 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))) = 93 := by
  decide +kernel

theorem n8_q7_zero_blk5 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))) = 84 := by
  decide +kernel

theorem n8_q7_zero_blk6 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))) = 94 := by
  decide +kernel

theorem n8_q7_zero_blk7 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))) = 84 := by
  decide +kernel

theorem n8_q7_zero_blk8 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))) = 111 := by
  decide +kernel

theorem n8_q7_zero_blk9 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))) = 87 := by
  decide +kernel

theorem n8_q7_zero_blk10 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))) = 106 := by
  decide +kernel

theorem n8_q7_zero_blk11 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))) = 96 := by
  decide +kernel

theorem n8_q7_zero_blk12 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))))) = 98 := by
  decide +kernel

theorem n8_q7_zero_blk13 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))))) = 103 := by
  decide +kernel

theorem n8_q7_unit_blk0 : orbitOccSum 8 60 true false false 7 (unitCode 8 0) = 73 := by
  decide +kernel

theorem n8_q7_unit_blk1 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (unitCode 8 0)) = 97 := by
  decide +kernel

theorem n8_q7_unit_blk2 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (unitCode 8 0))) = 76 := by
  decide +kernel

theorem n8_q7_unit_blk3 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))) = 82 := by
  decide +kernel

theorem n8_q7_unit_blk4 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))) = 90 := by
  decide +kernel

theorem n8_q7_unit_blk5 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))) = 67 := by
  decide +kernel

theorem n8_q7_unit_blk6 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))) = 94 := by
  decide +kernel

theorem n8_q7_unit_blk7 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))) = 78 := by
  decide +kernel

theorem n8_q7_unit_blk8 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))) = 92 := by
  decide +kernel

theorem n8_q7_unit_blk9 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))) = 70 := by
  decide +kernel

theorem n8_q7_unit_blk10 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))) = 92 := by
  decide +kernel

theorem n8_q7_unit_blk11 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))) = 83 := by
  decide +kernel

theorem n8_q7_unit_blk12 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))))) = 79 := by
  decide +kernel

theorem n8_q7_unit_blk13 : orbitOccSum 8 60 true false false 7 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))))) = 101 := by
  decide +kernel

set_option Elab.async false in
theorem n8_q7_zero : orbitOccSum 8 840 true false false 7 (zeroCode 8) = 1307 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 7 c =
        orbitOccSum 8 a true false false 7 c + orbitOccSum 8 b true false false 7 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q7_zero_blk0, n8_q7_zero_blk1, n8_q7_zero_blk2, n8_q7_zero_blk3,
    n8_q7_zero_blk4, n8_q7_zero_blk5, n8_q7_zero_blk6, n8_q7_zero_blk7,
    n8_q7_zero_blk8, n8_q7_zero_blk9, n8_q7_zero_blk10, n8_q7_zero_blk11,
    n8_q7_zero_blk12, n8_q7_zero_blk13]

set_option Elab.async false in
theorem n8_q7_unit : orbitOccSum 8 840 true false false 7 (unitCode 8 0) = 1174 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 7 c =
        orbitOccSum 8 a true false false 7 c + orbitOccSum 8 b true false false 7 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q7_unit_blk0, n8_q7_unit_blk1, n8_q7_unit_blk2, n8_q7_unit_blk3,
    n8_q7_unit_blk4, n8_q7_unit_blk5, n8_q7_unit_blk6, n8_q7_unit_blk7,
    n8_q7_unit_blk8, n8_q7_unit_blk9, n8_q7_unit_blk10, n8_q7_unit_blk11,
    n8_q7_unit_blk12, n8_q7_unit_blk13]

theorem n8_q16_zero_blk0 : orbitOccSum 8 60 true false false 16 (zeroCode 8) = 103 := by
  decide +kernel

theorem n8_q16_zero_blk1 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (zeroCode 8)) = 98 := by
  decide +kernel

theorem n8_q16_zero_blk2 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (zeroCode 8))) = 96 := by
  decide +kernel

theorem n8_q16_zero_blk3 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))) = 106 := by
  decide +kernel

theorem n8_q16_zero_blk4 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))) = 87 := by
  decide +kernel

theorem n8_q16_zero_blk5 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))) = 111 := by
  decide +kernel

theorem n8_q16_zero_blk6 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))) = 84 := by
  decide +kernel

theorem n8_q16_zero_blk7 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))) = 94 := by
  decide +kernel

theorem n8_q16_zero_blk8 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))) = 84 := by
  decide +kernel

theorem n8_q16_zero_blk9 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))) = 93 := by
  decide +kernel

theorem n8_q16_zero_blk10 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))) = 85 := by
  decide +kernel

theorem n8_q16_zero_blk11 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))) = 90 := by
  decide +kernel

theorem n8_q16_zero_blk12 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))))) = 92 := by
  decide +kernel

theorem n8_q16_zero_blk13 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))))) = 84 := by
  decide +kernel

theorem n8_q16_unit_blk0 : orbitOccSum 8 60 true false false 16 (unitCode 8 0) = 95 := by
  decide +kernel

theorem n8_q16_unit_blk1 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (unitCode 8 0)) = 71 := by
  decide +kernel

theorem n8_q16_unit_blk2 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (unitCode 8 0))) = 88 := by
  decide +kernel

theorem n8_q16_unit_blk3 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))) = 109 := by
  decide +kernel

theorem n8_q16_unit_blk4 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))) = 72 := by
  decide +kernel

theorem n8_q16_unit_blk5 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))) = 107 := by
  decide +kernel

theorem n8_q16_unit_blk6 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))) = 77 := by
  decide +kernel

theorem n8_q16_unit_blk7 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))) = 93 := by
  decide +kernel

theorem n8_q16_unit_blk8 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))) = 81 := by
  decide +kernel

theorem n8_q16_unit_blk9 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))) = 90 := by
  decide +kernel

theorem n8_q16_unit_blk10 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))) = 77 := by
  decide +kernel

theorem n8_q16_unit_blk11 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))) = 86 := by
  decide +kernel

theorem n8_q16_unit_blk12 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))))) = 92 := by
  decide +kernel

theorem n8_q16_unit_blk13 : orbitOccSum 8 60 true false false 16 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))))) = 74 := by
  decide +kernel

set_option Elab.async false in
theorem n8_q16_zero : orbitOccSum 8 840 true false false 16 (zeroCode 8) = 1307 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 16 c =
        orbitOccSum 8 a true false false 16 c + orbitOccSum 8 b true false false 16 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q16_zero_blk0, n8_q16_zero_blk1, n8_q16_zero_blk2, n8_q16_zero_blk3,
    n8_q16_zero_blk4, n8_q16_zero_blk5, n8_q16_zero_blk6, n8_q16_zero_blk7,
    n8_q16_zero_blk8, n8_q16_zero_blk9, n8_q16_zero_blk10, n8_q16_zero_blk11,
    n8_q16_zero_blk12, n8_q16_zero_blk13]

set_option Elab.async false in
theorem n8_q16_unit : orbitOccSum 8 840 true false false 16 (unitCode 8 0) = 1212 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 16 c =
        orbitOccSum 8 a true false false 16 c + orbitOccSum 8 b true false false 16 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q16_unit_blk0, n8_q16_unit_blk1, n8_q16_unit_blk2, n8_q16_unit_blk3,
    n8_q16_unit_blk4, n8_q16_unit_blk5, n8_q16_unit_blk6, n8_q16_unit_blk7,
    n8_q16_unit_blk8, n8_q16_unit_blk9, n8_q16_unit_blk10, n8_q16_unit_blk11,
    n8_q16_unit_blk12, n8_q16_unit_blk13]

theorem n8_q17_zero_blk0 : orbitOccSum 8 60 true false false 17 (zeroCode 8) = 90 := by
  decide +kernel

theorem n8_q17_zero_blk1 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (zeroCode 8)) = 89 := by
  decide +kernel

theorem n8_q17_zero_blk2 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (zeroCode 8))) = 93 := by
  decide +kernel

theorem n8_q17_zero_blk3 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))) = 70 := by
  decide +kernel

theorem n8_q17_zero_blk4 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))) = 92 := by
  decide +kernel

theorem n8_q17_zero_blk5 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))) = 65 := by
  decide +kernel

theorem n8_q17_zero_blk6 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))) = 75 := by
  decide +kernel

theorem n8_q17_zero_blk7 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))) = 95 := by
  decide +kernel

theorem n8_q17_zero_blk8 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))) = 73 := by
  decide +kernel

theorem n8_q17_zero_blk9 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))) = 92 := by
  decide +kernel

theorem n8_q17_zero_blk10 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))) = 75 := by
  decide +kernel

theorem n8_q17_zero_blk11 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))) = 85 := by
  decide +kernel

theorem n8_q17_zero_blk12 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8))))))))))))) = 78 := by
  decide +kernel

theorem n8_q17_zero_blk13 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (zeroCode 8)))))))))))))) = 71 := by
  decide +kernel

theorem n8_q17_unit_blk0 : orbitOccSum 8 60 true false false 17 (unitCode 8 0) = 94 := by
  decide +kernel

theorem n8_q17_unit_blk1 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (unitCode 8 0)) = 85 := by
  decide +kernel

theorem n8_q17_unit_blk2 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (unitCode 8 0))) = 107 := by
  decide +kernel

theorem n8_q17_unit_blk3 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))) = 76 := by
  decide +kernel

theorem n8_q17_unit_blk4 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))) = 113 := by
  decide +kernel

theorem n8_q17_unit_blk5 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))) = 73 := by
  decide +kernel

theorem n8_q17_unit_blk6 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))) = 88 := by
  decide +kernel

theorem n8_q17_unit_blk7 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))) = 96 := by
  decide +kernel

theorem n8_q17_unit_blk8 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))) = 79 := by
  decide +kernel

theorem n8_q17_unit_blk9 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))) = 95 := by
  decide +kernel

theorem n8_q17_unit_blk10 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))) = 84 := by
  decide +kernel

theorem n8_q17_unit_blk11 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))) = 89 := by
  decide +kernel

theorem n8_q17_unit_blk12 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0))))))))))))) = 78 := by
  decide +kernel

theorem n8_q17_unit_blk13 : orbitOccSum 8 60 true false false 17 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (rotN 8 60 (unitCode 8 0)))))))))))))) = 81 := by
  decide +kernel

set_option Elab.async false in
theorem n8_q17_zero : orbitOccSum 8 840 true false false 17 (zeroCode 8) = 1143 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 17 c =
        orbitOccSum 8 a true false false 17 c + orbitOccSum 8 b true false false 17 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q17_zero_blk0, n8_q17_zero_blk1, n8_q17_zero_blk2, n8_q17_zero_blk3,
    n8_q17_zero_blk4, n8_q17_zero_blk5, n8_q17_zero_blk6, n8_q17_zero_blk7,
    n8_q17_zero_blk8, n8_q17_zero_blk9, n8_q17_zero_blk10, n8_q17_zero_blk11,
    n8_q17_zero_blk12, n8_q17_zero_blk13]

set_option Elab.async false in
theorem n8_q17_unit : orbitOccSum 8 840 true false false 17 (unitCode 8 0) = 1238 := by
  have h : ∀ (a b : Nat) (c : List Nat),
      orbitOccSum 8 (a + b) true false false 17 c =
        orbitOccSum 8 a true false false 17 c + orbitOccSum 8 b true false false 17 (rotN 8 a c) :=
    fun a b c => sumScalarOverOrbit_orbitPerms_add _ 8 a b c
  rw [show (840 : Nat) = 60 + 780 from rfl, h, show (780 : Nat) = 60 + 720 from rfl, h,
    show (720 : Nat) = 60 + 660 from rfl, h, show (660 : Nat) = 60 + 600 from rfl, h,
    show (600 : Nat) = 60 + 540 from rfl, h, show (540 : Nat) = 60 + 480 from rfl, h,
    show (480 : Nat) = 60 + 420 from rfl, h, show (420 : Nat) = 60 + 360 from rfl, h,
    show (360 : Nat) = 60 + 300 from rfl, h, show (300 : Nat) = 60 + 240 from rfl, h,
    show (240 : Nat) = 60 + 180 from rfl, h, show (180 : Nat) = 60 + 120 from rfl, h,
    show (120 : Nat) = 60 + 60 from rfl, h]
  rw [n8_q17_unit_blk0, n8_q17_unit_blk1, n8_q17_unit_blk2, n8_q17_unit_blk3,
    n8_q17_unit_blk4, n8_q17_unit_blk5, n8_q17_unit_blk6, n8_q17_unit_blk7,
    n8_q17_unit_blk8, n8_q17_unit_blk9, n8_q17_unit_blk10, n8_q17_unit_blk11,
    n8_q17_unit_blk12, n8_q17_unit_blk13]

theorem except8_q6 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) =>
    (occGen (pat4 6) (adjOf true false false) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 1143) (s₂ := 1276) true false false 6 (codeZero 8) (codeUnit 8 0 (by omega))
    orbitPeriod_eight (by decide)
    (by rw [codeList_codeZero]; exact n8_q6_zero)
    (by rw [codeList_codeUnit]; exact n8_q6_unit)

theorem except8_q7 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) =>
    (occGen (pat4 7) (adjOf true false false) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 1307) (s₂ := 1174) true false false 7 (codeZero 8) (codeUnit 8 0 (by omega))
    orbitPeriod_eight (by decide)
    (by rw [codeList_codeZero]; exact n8_q7_zero)
    (by rw [codeList_codeUnit]; exact n8_q7_unit)

theorem except8_q16 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) =>
    (occGen (pat4 16) (adjOf true false false) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 1307) (s₂ := 1212) true false false 16 (codeZero 8) (codeUnit 8 0 (by omega))
    orbitPeriod_eight (by decide)
    (by rw [codeList_codeZero]; exact n8_q16_zero)
    (by rw [codeList_codeUnit]; exact n8_q16_unit)

theorem except8_q17 : ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin 8) =>
    (occGen (pat4 17) (adjOf true false false) σ : ℤ)) :=
  not_homomesic_of_orbit_sums (s₁ := 1143) (s₂ := 1238) true false false 17 (codeZero 8) (codeUnit 8 0 (by omega))
    orbitPeriod_eight (by decide)
    (by rw [codeList_codeZero]; exact n8_q17_zero)
    (by rw [codeList_codeUnit]; exact n8_q17_unit)
end LehmerCharExcept
