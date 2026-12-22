import Proofs.LehmerChar_Except9Base

/-! Orbit sum at `n = 9`, mask `001`, pattern index 22, orbit of `zeroCode 9`. -/

set_option Elab.async false

namespace LehmerCharExcept

open LehmerHomomesy

theorem n9_q22_zero_blk0 : orbitOccSum 9 120 false false true 22 [0, 0, 0, 0, 0, 0, 0, 0, 0] = 218 := by
  decide +kernel

theorem n9_q22_zero_blk1 : orbitOccSum 9 120 false false true 22 [3, 0, 1, 0, 0, 0, 0, 0, 0] = 245 := by
  decide +kernel

theorem n9_q22_zero_blk2 : orbitOccSum 9 120 false false true 22 [6, 0, 2, 0, 0, 0, 0, 0, 0] = 243 := by
  decide +kernel

theorem n9_q22_zero_blk3 : orbitOccSum 9 120 false false true 22 [0, 0, 3, 0, 0, 0, 0, 0, 0] = 219 := by
  decide +kernel

theorem n9_q22_zero_blk4 : orbitOccSum 9 120 false false true 22 [3, 0, 4, 0, 0, 0, 0, 0, 0] = 232 := by
  decide +kernel

theorem n9_q22_zero_blk5 : orbitOccSum 9 120 false false true 22 [6, 0, 5, 0, 0, 0, 0, 0, 0] = 239 := by
  decide +kernel

theorem n9_q22_zero_blk6 : orbitOccSum 9 120 false false true 22 [0, 0, 6, 0, 0, 0, 0, 0, 0] = 231 := by
  decide +kernel

theorem n9_q22_zero_blk7 : orbitOccSum 9 120 false false true 22 [3, 0, 0, 0, 0, 0, 0, 0, 0] = 254 := by
  decide +kernel

theorem n9_q22_zero_blk8 : orbitOccSum 9 120 false false true 22 [6, 0, 1, 0, 0, 0, 0, 0, 0] = 234 := by
  decide +kernel

theorem n9_q22_zero_blk9 : orbitOccSum 9 120 false false true 22 [0, 0, 2, 0, 0, 0, 0, 0, 0] = 209 := by
  decide +kernel

theorem n9_q22_zero_blk10 : orbitOccSum 9 120 false false true 22 [3, 0, 3, 0, 0, 0, 0, 0, 0] = 236 := by
  decide +kernel

theorem n9_q22_zero_blk11 : orbitOccSum 9 120 false false true 22 [6, 0, 4, 0, 0, 0, 0, 0, 0] = 247 := by
  decide +kernel

theorem n9_q22_zero_blk12 : orbitOccSum 9 120 false false true 22 [0, 0, 5, 0, 0, 0, 0, 0, 0] = 211 := by
  decide +kernel

theorem n9_q22_zero_blk13 : orbitOccSum 9 120 false false true 22 [3, 0, 6, 0, 0, 0, 0, 0, 0] = 253 := by
  decide +kernel

theorem n9_q22_zero_blk14 : orbitOccSum 9 120 false false true 22 [6, 0, 0, 0, 0, 0, 0, 0, 0] = 243 := by
  decide +kernel

theorem n9_q22_zero_blk15 : orbitOccSum 9 120 false false true 22 [0, 0, 1, 0, 0, 0, 0, 0, 0] = 206 := by
  decide +kernel

theorem n9_q22_zero_blk16 : orbitOccSum 9 120 false false true 22 [3, 0, 2, 0, 0, 0, 0, 0, 0] = 225 := by
  decide +kernel

theorem n9_q22_zero_blk17 : orbitOccSum 9 120 false false true 22 [6, 0, 3, 0, 0, 0, 0, 0, 0] = 259 := by
  decide +kernel

theorem n9_q22_zero_blk18 : orbitOccSum 9 120 false false true 22 [0, 0, 4, 0, 0, 0, 0, 0, 0] = 222 := by
  decide +kernel

theorem n9_q22_zero_blk19 : orbitOccSum 9 120 false false true 22 [3, 0, 5, 0, 0, 0, 0, 0, 0] = 229 := by
  decide +kernel

theorem n9_q22_zero_blk20 : orbitOccSum 9 120 false false true 22 [6, 0, 6, 0, 0, 0, 0, 0, 0] = 242 := by
  decide +kernel

theorem n9_q22_zero_from19 : orbitOccSum 9 240 false false true 22 [3, 0, 5, 0, 0, 0, 0, 0, 0] = 471 :=
  orbitOccSum_cons 120 n9_q22_zero_blk19 n9_zero_rot19 n9_q22_zero_blk20
    (by decide) (by decide)

theorem n9_q22_zero_from18 : orbitOccSum 9 360 false false true 22 [0, 0, 4, 0, 0, 0, 0, 0, 0] = 693 :=
  orbitOccSum_cons 120 n9_q22_zero_blk18 n9_zero_rot18 n9_q22_zero_from19
    (by decide) (by decide)

theorem n9_q22_zero_from17 : orbitOccSum 9 480 false false true 22 [6, 0, 3, 0, 0, 0, 0, 0, 0] = 952 :=
  orbitOccSum_cons 120 n9_q22_zero_blk17 n9_zero_rot17 n9_q22_zero_from18
    (by decide) (by decide)

theorem n9_q22_zero_from16 : orbitOccSum 9 600 false false true 22 [3, 0, 2, 0, 0, 0, 0, 0, 0] = 1177 :=
  orbitOccSum_cons 120 n9_q22_zero_blk16 n9_zero_rot16 n9_q22_zero_from17
    (by decide) (by decide)

theorem n9_q22_zero_from15 : orbitOccSum 9 720 false false true 22 [0, 0, 1, 0, 0, 0, 0, 0, 0] = 1383 :=
  orbitOccSum_cons 120 n9_q22_zero_blk15 n9_zero_rot15 n9_q22_zero_from16
    (by decide) (by decide)

theorem n9_q22_zero_from14 : orbitOccSum 9 840 false false true 22 [6, 0, 0, 0, 0, 0, 0, 0, 0] = 1626 :=
  orbitOccSum_cons 120 n9_q22_zero_blk14 n9_zero_rot14 n9_q22_zero_from15
    (by decide) (by decide)

theorem n9_q22_zero_from13 : orbitOccSum 9 960 false false true 22 [3, 0, 6, 0, 0, 0, 0, 0, 0] = 1879 :=
  orbitOccSum_cons 120 n9_q22_zero_blk13 n9_zero_rot13 n9_q22_zero_from14
    (by decide) (by decide)

theorem n9_q22_zero_from12 : orbitOccSum 9 1080 false false true 22 [0, 0, 5, 0, 0, 0, 0, 0, 0] = 2090 :=
  orbitOccSum_cons 120 n9_q22_zero_blk12 n9_zero_rot12 n9_q22_zero_from13
    (by decide) (by decide)

theorem n9_q22_zero_from11 : orbitOccSum 9 1200 false false true 22 [6, 0, 4, 0, 0, 0, 0, 0, 0] = 2337 :=
  orbitOccSum_cons 120 n9_q22_zero_blk11 n9_zero_rot11 n9_q22_zero_from12
    (by decide) (by decide)

theorem n9_q22_zero_from10 : orbitOccSum 9 1320 false false true 22 [3, 0, 3, 0, 0, 0, 0, 0, 0] = 2573 :=
  orbitOccSum_cons 120 n9_q22_zero_blk10 n9_zero_rot10 n9_q22_zero_from11
    (by decide) (by decide)

theorem n9_q22_zero_from9 : orbitOccSum 9 1440 false false true 22 [0, 0, 2, 0, 0, 0, 0, 0, 0] = 2782 :=
  orbitOccSum_cons 120 n9_q22_zero_blk9 n9_zero_rot9 n9_q22_zero_from10
    (by decide) (by decide)

theorem n9_q22_zero_from8 : orbitOccSum 9 1560 false false true 22 [6, 0, 1, 0, 0, 0, 0, 0, 0] = 3016 :=
  orbitOccSum_cons 120 n9_q22_zero_blk8 n9_zero_rot8 n9_q22_zero_from9
    (by decide) (by decide)

theorem n9_q22_zero_from7 : orbitOccSum 9 1680 false false true 22 [3, 0, 0, 0, 0, 0, 0, 0, 0] = 3270 :=
  orbitOccSum_cons 120 n9_q22_zero_blk7 n9_zero_rot7 n9_q22_zero_from8
    (by decide) (by decide)

theorem n9_q22_zero_from6 : orbitOccSum 9 1800 false false true 22 [0, 0, 6, 0, 0, 0, 0, 0, 0] = 3501 :=
  orbitOccSum_cons 120 n9_q22_zero_blk6 n9_zero_rot6 n9_q22_zero_from7
    (by decide) (by decide)

theorem n9_q22_zero_from5 : orbitOccSum 9 1920 false false true 22 [6, 0, 5, 0, 0, 0, 0, 0, 0] = 3740 :=
  orbitOccSum_cons 120 n9_q22_zero_blk5 n9_zero_rot5 n9_q22_zero_from6
    (by decide) (by decide)

theorem n9_q22_zero_from4 : orbitOccSum 9 2040 false false true 22 [3, 0, 4, 0, 0, 0, 0, 0, 0] = 3972 :=
  orbitOccSum_cons 120 n9_q22_zero_blk4 n9_zero_rot4 n9_q22_zero_from5
    (by decide) (by decide)

theorem n9_q22_zero_from3 : orbitOccSum 9 2160 false false true 22 [0, 0, 3, 0, 0, 0, 0, 0, 0] = 4191 :=
  orbitOccSum_cons 120 n9_q22_zero_blk3 n9_zero_rot3 n9_q22_zero_from4
    (by decide) (by decide)

theorem n9_q22_zero_from2 : orbitOccSum 9 2280 false false true 22 [6, 0, 2, 0, 0, 0, 0, 0, 0] = 4434 :=
  orbitOccSum_cons 120 n9_q22_zero_blk2 n9_zero_rot2 n9_q22_zero_from3
    (by decide) (by decide)

theorem n9_q22_zero_from1 : orbitOccSum 9 2400 false false true 22 [3, 0, 1, 0, 0, 0, 0, 0, 0] = 4679 :=
  orbitOccSum_cons 120 n9_q22_zero_blk1 n9_zero_rot1 n9_q22_zero_from2
    (by decide) (by decide)

theorem n9_q22_zero_from0 : orbitOccSum 9 2520 false false true 22 [0, 0, 0, 0, 0, 0, 0, 0, 0] = 4897 :=
  orbitOccSum_cons 120 n9_q22_zero_blk0 n9_zero_rot0 n9_q22_zero_from1
    (by decide) (by decide)

theorem n9_q22_zero : orbitOccSum 9 2520 false false true 22 (zeroCode 9) = 4897 := by
  rw [n9_zero_code]
  exact n9_q22_zero_from0

end LehmerCharExcept
