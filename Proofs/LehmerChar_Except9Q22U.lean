import Proofs.LehmerChar_Except9Base

/-! Orbit sum at `n = 9`, mask `001`, pattern index 22, orbit of `unitCode 9 0`. -/

set_option Elab.async false

namespace LehmerCharExcept

open LehmerHomomesy

theorem n9_q22_unit_blk0 : orbitOccSum 9 120 false false true 22 [1, 0, 0, 0, 0, 0, 0, 0, 0] = 225 := by
  decide +kernel

theorem n9_q22_unit_blk1 : orbitOccSum 9 120 false false true 22 [4, 0, 1, 0, 0, 0, 0, 0, 0] = 242 := by
  decide +kernel

theorem n9_q22_unit_blk2 : orbitOccSum 9 120 false false true 22 [7, 0, 2, 0, 0, 0, 0, 0, 0] = 220 := by
  decide +kernel

theorem n9_q22_unit_blk3 : orbitOccSum 9 120 false false true 22 [1, 0, 3, 0, 0, 0, 0, 0, 0] = 217 := by
  decide +kernel

theorem n9_q22_unit_blk4 : orbitOccSum 9 120 false false true 22 [4, 0, 4, 0, 0, 0, 0, 0, 0] = 230 := by
  decide +kernel

theorem n9_q22_unit_blk5 : orbitOccSum 9 120 false false true 22 [7, 0, 5, 0, 0, 0, 0, 0, 0] = 223 := by
  decide +kernel

theorem n9_q22_unit_blk6 : orbitOccSum 9 120 false false true 22 [1, 0, 6, 0, 0, 0, 0, 0, 0] = 227 := by
  decide +kernel

theorem n9_q22_unit_blk7 : orbitOccSum 9 120 false false true 22 [4, 0, 0, 0, 0, 0, 0, 0, 0] = 256 := by
  decide +kernel

theorem n9_q22_unit_blk8 : orbitOccSum 9 120 false false true 22 [7, 0, 1, 0, 0, 0, 0, 0, 0] = 212 := by
  decide +kernel

theorem n9_q22_unit_blk9 : orbitOccSum 9 120 false false true 22 [1, 0, 2, 0, 0, 0, 0, 0, 0] = 204 := by
  decide +kernel

theorem n9_q22_unit_blk10 : orbitOccSum 9 120 false false true 22 [4, 0, 3, 0, 0, 0, 0, 0, 0] = 243 := by
  decide +kernel

theorem n9_q22_unit_blk11 : orbitOccSum 9 120 false false true 22 [7, 0, 4, 0, 0, 0, 0, 0, 0] = 232 := by
  decide +kernel

theorem n9_q22_unit_blk12 : orbitOccSum 9 120 false false true 22 [1, 0, 5, 0, 0, 0, 0, 0, 0] = 213 := by
  decide +kernel

theorem n9_q22_unit_blk13 : orbitOccSum 9 120 false false true 22 [4, 0, 6, 0, 0, 0, 0, 0, 0] = 250 := by
  decide +kernel

theorem n9_q22_unit_blk14 : orbitOccSum 9 120 false false true 22 [7, 0, 0, 0, 0, 0, 0, 0, 0] = 213 := by
  decide +kernel

theorem n9_q22_unit_blk15 : orbitOccSum 9 120 false false true 22 [1, 0, 1, 0, 0, 0, 0, 0, 0] = 212 := by
  decide +kernel

theorem n9_q22_unit_blk16 : orbitOccSum 9 120 false false true 22 [4, 0, 2, 0, 0, 0, 0, 0, 0] = 241 := by
  decide +kernel

theorem n9_q22_unit_blk17 : orbitOccSum 9 120 false false true 22 [7, 0, 3, 0, 0, 0, 0, 0, 0] = 233 := by
  decide +kernel

theorem n9_q22_unit_blk18 : orbitOccSum 9 120 false false true 22 [1, 0, 4, 0, 0, 0, 0, 0, 0] = 211 := by
  decide +kernel

theorem n9_q22_unit_blk19 : orbitOccSum 9 120 false false true 22 [4, 0, 5, 0, 0, 0, 0, 0, 0] = 234 := by
  decide +kernel

theorem n9_q22_unit_blk20 : orbitOccSum 9 120 false false true 22 [7, 0, 6, 0, 0, 0, 0, 0, 0] = 232 := by
  decide +kernel

theorem n9_q22_unit_from19 : orbitOccSum 9 240 false false true 22 [4, 0, 5, 0, 0, 0, 0, 0, 0] = 466 :=
  orbitOccSum_cons 120 n9_q22_unit_blk19 n9_unit_rot19 n9_q22_unit_blk20
    (by decide) (by decide)

theorem n9_q22_unit_from18 : orbitOccSum 9 360 false false true 22 [1, 0, 4, 0, 0, 0, 0, 0, 0] = 677 :=
  orbitOccSum_cons 120 n9_q22_unit_blk18 n9_unit_rot18 n9_q22_unit_from19
    (by decide) (by decide)

theorem n9_q22_unit_from17 : orbitOccSum 9 480 false false true 22 [7, 0, 3, 0, 0, 0, 0, 0, 0] = 910 :=
  orbitOccSum_cons 120 n9_q22_unit_blk17 n9_unit_rot17 n9_q22_unit_from18
    (by decide) (by decide)

theorem n9_q22_unit_from16 : orbitOccSum 9 600 false false true 22 [4, 0, 2, 0, 0, 0, 0, 0, 0] = 1151 :=
  orbitOccSum_cons 120 n9_q22_unit_blk16 n9_unit_rot16 n9_q22_unit_from17
    (by decide) (by decide)

theorem n9_q22_unit_from15 : orbitOccSum 9 720 false false true 22 [1, 0, 1, 0, 0, 0, 0, 0, 0] = 1363 :=
  orbitOccSum_cons 120 n9_q22_unit_blk15 n9_unit_rot15 n9_q22_unit_from16
    (by decide) (by decide)

theorem n9_q22_unit_from14 : orbitOccSum 9 840 false false true 22 [7, 0, 0, 0, 0, 0, 0, 0, 0] = 1576 :=
  orbitOccSum_cons 120 n9_q22_unit_blk14 n9_unit_rot14 n9_q22_unit_from15
    (by decide) (by decide)

theorem n9_q22_unit_from13 : orbitOccSum 9 960 false false true 22 [4, 0, 6, 0, 0, 0, 0, 0, 0] = 1826 :=
  orbitOccSum_cons 120 n9_q22_unit_blk13 n9_unit_rot13 n9_q22_unit_from14
    (by decide) (by decide)

theorem n9_q22_unit_from12 : orbitOccSum 9 1080 false false true 22 [1, 0, 5, 0, 0, 0, 0, 0, 0] = 2039 :=
  orbitOccSum_cons 120 n9_q22_unit_blk12 n9_unit_rot12 n9_q22_unit_from13
    (by decide) (by decide)

theorem n9_q22_unit_from11 : orbitOccSum 9 1200 false false true 22 [7, 0, 4, 0, 0, 0, 0, 0, 0] = 2271 :=
  orbitOccSum_cons 120 n9_q22_unit_blk11 n9_unit_rot11 n9_q22_unit_from12
    (by decide) (by decide)

theorem n9_q22_unit_from10 : orbitOccSum 9 1320 false false true 22 [4, 0, 3, 0, 0, 0, 0, 0, 0] = 2514 :=
  orbitOccSum_cons 120 n9_q22_unit_blk10 n9_unit_rot10 n9_q22_unit_from11
    (by decide) (by decide)

theorem n9_q22_unit_from9 : orbitOccSum 9 1440 false false true 22 [1, 0, 2, 0, 0, 0, 0, 0, 0] = 2718 :=
  orbitOccSum_cons 120 n9_q22_unit_blk9 n9_unit_rot9 n9_q22_unit_from10
    (by decide) (by decide)

theorem n9_q22_unit_from8 : orbitOccSum 9 1560 false false true 22 [7, 0, 1, 0, 0, 0, 0, 0, 0] = 2930 :=
  orbitOccSum_cons 120 n9_q22_unit_blk8 n9_unit_rot8 n9_q22_unit_from9
    (by decide) (by decide)

theorem n9_q22_unit_from7 : orbitOccSum 9 1680 false false true 22 [4, 0, 0, 0, 0, 0, 0, 0, 0] = 3186 :=
  orbitOccSum_cons 120 n9_q22_unit_blk7 n9_unit_rot7 n9_q22_unit_from8
    (by decide) (by decide)

theorem n9_q22_unit_from6 : orbitOccSum 9 1800 false false true 22 [1, 0, 6, 0, 0, 0, 0, 0, 0] = 3413 :=
  orbitOccSum_cons 120 n9_q22_unit_blk6 n9_unit_rot6 n9_q22_unit_from7
    (by decide) (by decide)

theorem n9_q22_unit_from5 : orbitOccSum 9 1920 false false true 22 [7, 0, 5, 0, 0, 0, 0, 0, 0] = 3636 :=
  orbitOccSum_cons 120 n9_q22_unit_blk5 n9_unit_rot5 n9_q22_unit_from6
    (by decide) (by decide)

theorem n9_q22_unit_from4 : orbitOccSum 9 2040 false false true 22 [4, 0, 4, 0, 0, 0, 0, 0, 0] = 3866 :=
  orbitOccSum_cons 120 n9_q22_unit_blk4 n9_unit_rot4 n9_q22_unit_from5
    (by decide) (by decide)

theorem n9_q22_unit_from3 : orbitOccSum 9 2160 false false true 22 [1, 0, 3, 0, 0, 0, 0, 0, 0] = 4083 :=
  orbitOccSum_cons 120 n9_q22_unit_blk3 n9_unit_rot3 n9_q22_unit_from4
    (by decide) (by decide)

theorem n9_q22_unit_from2 : orbitOccSum 9 2280 false false true 22 [7, 0, 2, 0, 0, 0, 0, 0, 0] = 4303 :=
  orbitOccSum_cons 120 n9_q22_unit_blk2 n9_unit_rot2 n9_q22_unit_from3
    (by decide) (by decide)

theorem n9_q22_unit_from1 : orbitOccSum 9 2400 false false true 22 [4, 0, 1, 0, 0, 0, 0, 0, 0] = 4545 :=
  orbitOccSum_cons 120 n9_q22_unit_blk1 n9_unit_rot1 n9_q22_unit_from2
    (by decide) (by decide)

theorem n9_q22_unit_from0 : orbitOccSum 9 2520 false false true 22 [1, 0, 0, 0, 0, 0, 0, 0, 0] = 4770 :=
  orbitOccSum_cons 120 n9_q22_unit_blk0 n9_unit_rot0 n9_q22_unit_from1
    (by decide) (by decide)

theorem n9_q22_unit : orbitOccSum 9 2520 false false true 22 (unitCode 9 0) = 4770 := by
  rw [n9_unit_code]
  exact n9_q22_unit_from0

end LehmerCharExcept
