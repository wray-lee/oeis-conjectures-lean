import Proofs.LehmerEdge_Mask101
import Proofs.LehmerEdge_K7Case

/-!
Length 7: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_7 : capOK 7 4429 = true := by decide +kernel

theorem upto101_7_10 : allLt 10 (fun i => Nat.beq i 2 || test101 7 i) = true := by
  decide +kernel
theorem test101_7_10 : allLt 4 (fun i => Nat.beq (10 + i) 2 || test101 7 (10 + i)) = true := by
  decide +kernel
theorem upto101_7_14 : allLt 14 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_10 test101_7_10
theorem test101_7_14 : allLt 4 (fun i => Nat.beq (14 + i) 2 || test101 7 (14 + i)) = true := by
  decide +kernel
theorem upto101_7_18 : allLt 18 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_14 test101_7_14
theorem test101_7_18 : allLt 4 (fun i => Nat.beq (18 + i) 2 || test101 7 (18 + i)) = true := by
  decide +kernel
theorem upto101_7_22 : allLt 22 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_18 test101_7_18
theorem test101_7_22 : allLt 6 (fun i => Nat.beq (22 + i) 2 || test101 7 (22 + i)) = true := by
  decide +kernel
theorem upto101_7_28 : allLt 28 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_22 test101_7_22
theorem test101_7_28 : allLt 6 (fun i => Nat.beq (28 + i) 2 || test101 7 (28 + i)) = true := by
  decide +kernel
theorem upto101_7_34 : allLt 34 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_28 test101_7_28
theorem test101_7_34 : allLt 6 (fun i => Nat.beq (34 + i) 2 || test101 7 (34 + i)) = true := by
  decide +kernel
theorem upto101_7_40 : allLt 40 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_34 test101_7_34
theorem test101_7_40 : allLt 8 (fun i => Nat.beq (40 + i) 2 || test101 7 (40 + i)) = true := by
  decide +kernel
theorem upto101_7_48 : allLt 48 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_40 test101_7_40
theorem test101_7_48 : allLt 8 (fun i => Nat.beq (48 + i) 2 || test101 7 (48 + i)) = true := by
  decide +kernel
theorem upto101_7_56 : allLt 56 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_48 test101_7_48
theorem test101_7_56 : allLt 8 (fun i => Nat.beq (56 + i) 2 || test101 7 (56 + i)) = true := by
  decide +kernel
theorem upto101_7_64 : allLt 64 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_56 test101_7_56
theorem test101_7_64 : allLt 8 (fun i => Nat.beq (64 + i) 2 || test101 7 (64 + i)) = true := by
  decide +kernel
theorem upto101_7_72 : allLt 72 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_64 test101_7_64
theorem test101_7_72 : allLt 8 (fun i => Nat.beq (72 + i) 2 || test101 7 (72 + i)) = true := by
  decide +kernel
theorem upto101_7_80 : allLt 80 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_72 test101_7_72
theorem test101_7_80 : allLt 8 (fun i => Nat.beq (80 + i) 2 || test101 7 (80 + i)) = true := by
  decide +kernel
theorem upto101_7_88 : allLt 88 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_80 test101_7_80
theorem test101_7_88 : allLt 8 (fun i => Nat.beq (88 + i) 2 || test101 7 (88 + i)) = true := by
  decide +kernel
theorem upto101_7_96 : allLt 96 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_88 test101_7_88
theorem test101_7_96 : allLt 8 (fun i => Nat.beq (96 + i) 2 || test101 7 (96 + i)) = true := by
  decide +kernel
theorem upto101_7_104 : allLt 104 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_96 test101_7_96
theorem test101_7_104 : allLt 12 (fun i => Nat.beq (104 + i) 2 || test101 7 (104 + i)) = true := by
  decide +kernel
theorem upto101_7_116 : allLt 116 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_104 test101_7_104
theorem test101_7_116 : allLt 16 (fun i => Nat.beq (116 + i) 2 || test101 7 (116 + i)) = true := by
  decide +kernel
theorem upto101_7_132 : allLt 132 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_116 test101_7_116
theorem test101_7_132 : allLt 16 (fun i => Nat.beq (132 + i) 2 || test101 7 (132 + i)) = true := by
  decide +kernel
theorem upto101_7_148 : allLt 148 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_132 test101_7_132
theorem test101_7_148 : allLt 16 (fun i => Nat.beq (148 + i) 2 || test101 7 (148 + i)) = true := by
  decide +kernel
theorem upto101_7_164 : allLt 164 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_148 test101_7_148
theorem test101_7_164 : allLt 16 (fun i => Nat.beq (164 + i) 2 || test101 7 (164 + i)) = true := by
  decide +kernel
theorem upto101_7_180 : allLt 180 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_164 test101_7_164
theorem test101_7_180 : allLt 16 (fun i => Nat.beq (180 + i) 2 || test101 7 (180 + i)) = true := by
  decide +kernel
theorem upto101_7_196 : allLt 196 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_180 test101_7_180
theorem test101_7_196 : allLt 16 (fun i => Nat.beq (196 + i) 2 || test101 7 (196 + i)) = true := by
  decide +kernel
theorem upto101_7_212 : allLt 212 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_196 test101_7_196
theorem test101_7_212 : allLt 16 (fun i => Nat.beq (212 + i) 2 || test101 7 (212 + i)) = true := by
  decide +kernel
theorem upto101_7_228 : allLt 228 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_212 test101_7_212
theorem test101_7_228 : allLt 24 (fun i => Nat.beq (228 + i) 2 || test101 7 (228 + i)) = true := by
  decide +kernel
theorem upto101_7_252 : allLt 252 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_228 test101_7_228
theorem test101_7_252 : allLt 30 (fun i => Nat.beq (252 + i) 2 || test101 7 (252 + i)) = true := by
  decide +kernel
theorem upto101_7_282 : allLt 282 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_252 test101_7_252
theorem test101_7_282 : allLt 30 (fun i => Nat.beq (282 + i) 2 || test101 7 (282 + i)) = true := by
  decide +kernel
theorem upto101_7_312 : allLt 312 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_282 test101_7_282
theorem test101_7_312 : allLt 30 (fun i => Nat.beq (312 + i) 2 || test101 7 (312 + i)) = true := by
  decide +kernel
theorem upto101_7_342 : allLt 342 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_312 test101_7_312
theorem test101_7_342 : allLt 30 (fun i => Nat.beq (342 + i) 2 || test101 7 (342 + i)) = true := by
  decide +kernel
theorem upto101_7_372 : allLt 372 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_342 test101_7_342
theorem test101_7_372 : allLt 30 (fun i => Nat.beq (372 + i) 2 || test101 7 (372 + i)) = true := by
  decide +kernel
theorem upto101_7_402 : allLt 402 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_372 test101_7_372
theorem test101_7_402 : allLt 30 (fun i => Nat.beq (402 + i) 2 || test101 7 (402 + i)) = true := by
  decide +kernel
theorem upto101_7_432 : allLt 432 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_402 test101_7_402
theorem test101_7_432 : allLt 30 (fun i => Nat.beq (432 + i) 2 || test101 7 (432 + i)) = true := by
  decide +kernel
theorem upto101_7_462 : allLt 462 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_432 test101_7_432
theorem test101_7_462 : allLt 30 (fun i => Nat.beq (462 + i) 2 || test101 7 (462 + i)) = true := by
  decide +kernel
theorem upto101_7_492 : allLt 492 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_462 test101_7_462
theorem test101_7_492 : allLt 30 (fun i => Nat.beq (492 + i) 2 || test101 7 (492 + i)) = true := by
  decide +kernel
theorem upto101_7_522 : allLt 522 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_492 test101_7_492
theorem test101_7_522 : allLt 30 (fun i => Nat.beq (522 + i) 2 || test101 7 (522 + i)) = true := by
  decide +kernel
theorem upto101_7_552 : allLt 552 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_522 test101_7_522
theorem test101_7_552 : allLt 30 (fun i => Nat.beq (552 + i) 2 || test101 7 (552 + i)) = true := by
  decide +kernel
theorem upto101_7_582 : allLt 582 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_552 test101_7_552
theorem test101_7_582 : allLt 30 (fun i => Nat.beq (582 + i) 2 || test101 7 (582 + i)) = true := by
  decide +kernel
theorem upto101_7_612 : allLt 612 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_582 test101_7_582
theorem test101_7_612 : allLt 30 (fun i => Nat.beq (612 + i) 2 || test101 7 (612 + i)) = true := by
  decide +kernel
theorem upto101_7_642 : allLt 642 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_612 test101_7_612
theorem test101_7_642 : allLt 30 (fun i => Nat.beq (642 + i) 2 || test101 7 (642 + i)) = true := by
  decide +kernel
theorem upto101_7_672 : allLt 672 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_642 test101_7_642
theorem test101_7_672 : allLt 30 (fun i => Nat.beq (672 + i) 2 || test101 7 (672 + i)) = true := by
  decide +kernel
theorem upto101_7_702 : allLt 702 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_672 test101_7_672
theorem test101_7_702 : allLt 30 (fun i => Nat.beq (702 + i) 2 || test101 7 (702 + i)) = true := by
  decide +kernel
theorem upto101_7_732 : allLt 732 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_702 test101_7_702
theorem test101_7_732 : allLt 30 (fun i => Nat.beq (732 + i) 2 || test101 7 (732 + i)) = true := by
  decide +kernel
theorem upto101_7_762 : allLt 762 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_732 test101_7_732
theorem test101_7_762 : allLt 30 (fun i => Nat.beq (762 + i) 2 || test101 7 (762 + i)) = true := by
  decide +kernel
theorem upto101_7_792 : allLt 792 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_762 test101_7_762
theorem test101_7_792 : allLt 30 (fun i => Nat.beq (792 + i) 2 || test101 7 (792 + i)) = true := by
  decide +kernel
theorem upto101_7_822 : allLt 822 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_792 test101_7_792
theorem test101_7_822 : allLt 30 (fun i => Nat.beq (822 + i) 2 || test101 7 (822 + i)) = true := by
  decide +kernel
theorem upto101_7_852 : allLt 852 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_822 test101_7_822
theorem test101_7_852 : allLt 30 (fun i => Nat.beq (852 + i) 2 || test101 7 (852 + i)) = true := by
  decide +kernel
theorem upto101_7_882 : allLt 882 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_852 test101_7_852
theorem test101_7_882 : allLt 30 (fun i => Nat.beq (882 + i) 2 || test101 7 (882 + i)) = true := by
  decide +kernel
theorem upto101_7_912 : allLt 912 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_882 test101_7_882
theorem test101_7_912 : allLt 30 (fun i => Nat.beq (912 + i) 2 || test101 7 (912 + i)) = true := by
  decide +kernel
theorem upto101_7_942 : allLt 942 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_912 test101_7_912
theorem test101_7_942 : allLt 30 (fun i => Nat.beq (942 + i) 2 || test101 7 (942 + i)) = true := by
  decide +kernel
theorem upto101_7_972 : allLt 972 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_942 test101_7_942
theorem test101_7_972 : allLt 30 (fun i => Nat.beq (972 + i) 2 || test101 7 (972 + i)) = true := by
  decide +kernel
theorem upto101_7_1002 : allLt 1002 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_972 test101_7_972
theorem test101_7_1002 : allLt 30 (fun i => Nat.beq (1002 + i) 2 || test101 7 (1002 + i)) = true := by
  decide +kernel
theorem upto101_7_1032 : allLt 1032 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1002 test101_7_1002
theorem test101_7_1032 : allLt 30 (fun i => Nat.beq (1032 + i) 2 || test101 7 (1032 + i)) = true := by
  decide +kernel
theorem upto101_7_1062 : allLt 1062 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1032 test101_7_1032
theorem test101_7_1062 : allLt 30 (fun i => Nat.beq (1062 + i) 2 || test101 7 (1062 + i)) = true := by
  decide +kernel
theorem upto101_7_1092 : allLt 1092 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1062 test101_7_1062
theorem test101_7_1092 : allLt 30 (fun i => Nat.beq (1092 + i) 2 || test101 7 (1092 + i)) = true := by
  decide +kernel
theorem upto101_7_1122 : allLt 1122 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1092 test101_7_1092
theorem test101_7_1122 : allLt 30 (fun i => Nat.beq (1122 + i) 2 || test101 7 (1122 + i)) = true := by
  decide +kernel
theorem upto101_7_1152 : allLt 1152 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1122 test101_7_1122
theorem test101_7_1152 : allLt 30 (fun i => Nat.beq (1152 + i) 2 || test101 7 (1152 + i)) = true := by
  decide +kernel
theorem upto101_7_1182 : allLt 1182 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1152 test101_7_1152
theorem test101_7_1182 : allLt 30 (fun i => Nat.beq (1182 + i) 2 || test101 7 (1182 + i)) = true := by
  decide +kernel
theorem upto101_7_1212 : allLt 1212 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1182 test101_7_1182
theorem test101_7_1212 : allLt 30 (fun i => Nat.beq (1212 + i) 2 || test101 7 (1212 + i)) = true := by
  decide +kernel
theorem upto101_7_1242 : allLt 1242 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1212 test101_7_1212
theorem test101_7_1242 : allLt 30 (fun i => Nat.beq (1242 + i) 2 || test101 7 (1242 + i)) = true := by
  decide +kernel
theorem upto101_7_1272 : allLt 1272 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1242 test101_7_1242
theorem test101_7_1272 : allLt 30 (fun i => Nat.beq (1272 + i) 2 || test101 7 (1272 + i)) = true := by
  decide +kernel
theorem upto101_7_1302 : allLt 1302 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1272 test101_7_1272
theorem test101_7_1302 : allLt 30 (fun i => Nat.beq (1302 + i) 2 || test101 7 (1302 + i)) = true := by
  decide +kernel
theorem upto101_7_1332 : allLt 1332 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1302 test101_7_1302
theorem test101_7_1332 : allLt 30 (fun i => Nat.beq (1332 + i) 2 || test101 7 (1332 + i)) = true := by
  decide +kernel
theorem upto101_7_1362 : allLt 1362 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1332 test101_7_1332
theorem test101_7_1362 : allLt 30 (fun i => Nat.beq (1362 + i) 2 || test101 7 (1362 + i)) = true := by
  decide +kernel
theorem upto101_7_1392 : allLt 1392 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1362 test101_7_1362
theorem test101_7_1392 : allLt 30 (fun i => Nat.beq (1392 + i) 2 || test101 7 (1392 + i)) = true := by
  decide +kernel
theorem upto101_7_1422 : allLt 1422 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1392 test101_7_1392
theorem test101_7_1422 : allLt 30 (fun i => Nat.beq (1422 + i) 2 || test101 7 (1422 + i)) = true := by
  decide +kernel
theorem upto101_7_1452 : allLt 1452 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1422 test101_7_1422
theorem test101_7_1452 : allLt 30 (fun i => Nat.beq (1452 + i) 2 || test101 7 (1452 + i)) = true := by
  decide +kernel
theorem upto101_7_1482 : allLt 1482 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1452 test101_7_1452
theorem test101_7_1482 : allLt 30 (fun i => Nat.beq (1482 + i) 2 || test101 7 (1482 + i)) = true := by
  decide +kernel
theorem upto101_7_1512 : allLt 1512 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1482 test101_7_1482
theorem test101_7_1512 : allLt 30 (fun i => Nat.beq (1512 + i) 2 || test101 7 (1512 + i)) = true := by
  decide +kernel
theorem upto101_7_1542 : allLt 1542 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1512 test101_7_1512
theorem test101_7_1542 : allLt 30 (fun i => Nat.beq (1542 + i) 2 || test101 7 (1542 + i)) = true := by
  decide +kernel
theorem upto101_7_1572 : allLt 1572 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1542 test101_7_1542
theorem test101_7_1572 : allLt 30 (fun i => Nat.beq (1572 + i) 2 || test101 7 (1572 + i)) = true := by
  decide +kernel
theorem upto101_7_1602 : allLt 1602 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1572 test101_7_1572
theorem test101_7_1602 : allLt 30 (fun i => Nat.beq (1602 + i) 2 || test101 7 (1602 + i)) = true := by
  decide +kernel
theorem upto101_7_1632 : allLt 1632 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1602 test101_7_1602
theorem test101_7_1632 : allLt 30 (fun i => Nat.beq (1632 + i) 2 || test101 7 (1632 + i)) = true := by
  decide +kernel
theorem upto101_7_1662 : allLt 1662 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1632 test101_7_1632
theorem test101_7_1662 : allLt 30 (fun i => Nat.beq (1662 + i) 2 || test101 7 (1662 + i)) = true := by
  decide +kernel
theorem upto101_7_1692 : allLt 1692 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1662 test101_7_1662
theorem test101_7_1692 : allLt 30 (fun i => Nat.beq (1692 + i) 2 || test101 7 (1692 + i)) = true := by
  decide +kernel
theorem upto101_7_1722 : allLt 1722 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1692 test101_7_1692
theorem test101_7_1722 : allLt 30 (fun i => Nat.beq (1722 + i) 2 || test101 7 (1722 + i)) = true := by
  decide +kernel
theorem upto101_7_1752 : allLt 1752 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1722 test101_7_1722
theorem test101_7_1752 : allLt 30 (fun i => Nat.beq (1752 + i) 2 || test101 7 (1752 + i)) = true := by
  decide +kernel
theorem upto101_7_1782 : allLt 1782 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1752 test101_7_1752
theorem test101_7_1782 : allLt 30 (fun i => Nat.beq (1782 + i) 2 || test101 7 (1782 + i)) = true := by
  decide +kernel
theorem upto101_7_1812 : allLt 1812 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1782 test101_7_1782
theorem test101_7_1812 : allLt 30 (fun i => Nat.beq (1812 + i) 2 || test101 7 (1812 + i)) = true := by
  decide +kernel
theorem upto101_7_1842 : allLt 1842 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1812 test101_7_1812
theorem test101_7_1842 : allLt 30 (fun i => Nat.beq (1842 + i) 2 || test101 7 (1842 + i)) = true := by
  decide +kernel
theorem upto101_7_1872 : allLt 1872 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1842 test101_7_1842
theorem test101_7_1872 : allLt 30 (fun i => Nat.beq (1872 + i) 2 || test101 7 (1872 + i)) = true := by
  decide +kernel
theorem upto101_7_1902 : allLt 1902 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1872 test101_7_1872
theorem test101_7_1902 : allLt 30 (fun i => Nat.beq (1902 + i) 2 || test101 7 (1902 + i)) = true := by
  decide +kernel
theorem upto101_7_1932 : allLt 1932 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1902 test101_7_1902
theorem test101_7_1932 : allLt 30 (fun i => Nat.beq (1932 + i) 2 || test101 7 (1932 + i)) = true := by
  decide +kernel
theorem upto101_7_1962 : allLt 1962 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1932 test101_7_1932
theorem test101_7_1962 : allLt 30 (fun i => Nat.beq (1962 + i) 2 || test101 7 (1962 + i)) = true := by
  decide +kernel
theorem upto101_7_1992 : allLt 1992 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1962 test101_7_1962
theorem test101_7_1992 : allLt 30 (fun i => Nat.beq (1992 + i) 2 || test101 7 (1992 + i)) = true := by
  decide +kernel
theorem upto101_7_2022 : allLt 2022 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_1992 test101_7_1992
theorem test101_7_2022 : allLt 30 (fun i => Nat.beq (2022 + i) 2 || test101 7 (2022 + i)) = true := by
  decide +kernel
theorem upto101_7_2052 : allLt 2052 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2022 test101_7_2022
theorem test101_7_2052 : allLt 30 (fun i => Nat.beq (2052 + i) 2 || test101 7 (2052 + i)) = true := by
  decide +kernel
theorem upto101_7_2082 : allLt 2082 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2052 test101_7_2052
theorem test101_7_2082 : allLt 30 (fun i => Nat.beq (2082 + i) 2 || test101 7 (2082 + i)) = true := by
  decide +kernel
theorem upto101_7_2112 : allLt 2112 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2082 test101_7_2082
theorem test101_7_2112 : allLt 30 (fun i => Nat.beq (2112 + i) 2 || test101 7 (2112 + i)) = true := by
  decide +kernel
theorem upto101_7_2142 : allLt 2142 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2112 test101_7_2112
theorem test101_7_2142 : allLt 30 (fun i => Nat.beq (2142 + i) 2 || test101 7 (2142 + i)) = true := by
  decide +kernel
theorem upto101_7_2172 : allLt 2172 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2142 test101_7_2142
theorem test101_7_2172 : allLt 30 (fun i => Nat.beq (2172 + i) 2 || test101 7 (2172 + i)) = true := by
  decide +kernel
theorem upto101_7_2202 : allLt 2202 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2172 test101_7_2172
theorem test101_7_2202 : allLt 30 (fun i => Nat.beq (2202 + i) 2 || test101 7 (2202 + i)) = true := by
  decide +kernel
theorem upto101_7_2232 : allLt 2232 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2202 test101_7_2202
theorem test101_7_2232 : allLt 30 (fun i => Nat.beq (2232 + i) 2 || test101 7 (2232 + i)) = true := by
  decide +kernel
theorem upto101_7_2262 : allLt 2262 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2232 test101_7_2232
theorem test101_7_2262 : allLt 30 (fun i => Nat.beq (2262 + i) 2 || test101 7 (2262 + i)) = true := by
  decide +kernel
theorem upto101_7_2292 : allLt 2292 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2262 test101_7_2262
theorem test101_7_2292 : allLt 30 (fun i => Nat.beq (2292 + i) 2 || test101 7 (2292 + i)) = true := by
  decide +kernel
theorem upto101_7_2322 : allLt 2322 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2292 test101_7_2292
theorem test101_7_2322 : allLt 30 (fun i => Nat.beq (2322 + i) 2 || test101 7 (2322 + i)) = true := by
  decide +kernel
theorem upto101_7_2352 : allLt 2352 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2322 test101_7_2322
theorem test101_7_2352 : allLt 30 (fun i => Nat.beq (2352 + i) 2 || test101 7 (2352 + i)) = true := by
  decide +kernel
theorem upto101_7_2382 : allLt 2382 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2352 test101_7_2352
theorem test101_7_2382 : allLt 30 (fun i => Nat.beq (2382 + i) 2 || test101 7 (2382 + i)) = true := by
  decide +kernel
theorem upto101_7_2412 : allLt 2412 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2382 test101_7_2382
theorem test101_7_2412 : allLt 30 (fun i => Nat.beq (2412 + i) 2 || test101 7 (2412 + i)) = true := by
  decide +kernel
theorem upto101_7_2442 : allLt 2442 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2412 test101_7_2412
theorem test101_7_2442 : allLt 30 (fun i => Nat.beq (2442 + i) 2 || test101 7 (2442 + i)) = true := by
  decide +kernel
theorem upto101_7_2472 : allLt 2472 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2442 test101_7_2442
theorem test101_7_2472 : allLt 30 (fun i => Nat.beq (2472 + i) 2 || test101 7 (2472 + i)) = true := by
  decide +kernel
theorem upto101_7_2502 : allLt 2502 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2472 test101_7_2472
theorem test101_7_2502 : allLt 30 (fun i => Nat.beq (2502 + i) 2 || test101 7 (2502 + i)) = true := by
  decide +kernel
theorem upto101_7_2532 : allLt 2532 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2502 test101_7_2502
theorem test101_7_2532 : allLt 30 (fun i => Nat.beq (2532 + i) 2 || test101 7 (2532 + i)) = true := by
  decide +kernel
theorem upto101_7_2562 : allLt 2562 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2532 test101_7_2532
theorem test101_7_2562 : allLt 30 (fun i => Nat.beq (2562 + i) 2 || test101 7 (2562 + i)) = true := by
  decide +kernel
theorem upto101_7_2592 : allLt 2592 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2562 test101_7_2562
theorem test101_7_2592 : allLt 30 (fun i => Nat.beq (2592 + i) 2 || test101 7 (2592 + i)) = true := by
  decide +kernel
theorem upto101_7_2622 : allLt 2622 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2592 test101_7_2592
theorem test101_7_2622 : allLt 30 (fun i => Nat.beq (2622 + i) 2 || test101 7 (2622 + i)) = true := by
  decide +kernel
theorem upto101_7_2652 : allLt 2652 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2622 test101_7_2622
theorem test101_7_2652 : allLt 30 (fun i => Nat.beq (2652 + i) 2 || test101 7 (2652 + i)) = true := by
  decide +kernel
theorem upto101_7_2682 : allLt 2682 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2652 test101_7_2652
theorem test101_7_2682 : allLt 30 (fun i => Nat.beq (2682 + i) 2 || test101 7 (2682 + i)) = true := by
  decide +kernel
theorem upto101_7_2712 : allLt 2712 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2682 test101_7_2682
theorem test101_7_2712 : allLt 30 (fun i => Nat.beq (2712 + i) 2 || test101 7 (2712 + i)) = true := by
  decide +kernel
theorem upto101_7_2742 : allLt 2742 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2712 test101_7_2712
theorem test101_7_2742 : allLt 30 (fun i => Nat.beq (2742 + i) 2 || test101 7 (2742 + i)) = true := by
  decide +kernel
theorem upto101_7_2772 : allLt 2772 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2742 test101_7_2742
theorem test101_7_2772 : allLt 30 (fun i => Nat.beq (2772 + i) 2 || test101 7 (2772 + i)) = true := by
  decide +kernel
theorem upto101_7_2802 : allLt 2802 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2772 test101_7_2772
theorem test101_7_2802 : allLt 30 (fun i => Nat.beq (2802 + i) 2 || test101 7 (2802 + i)) = true := by
  decide +kernel
theorem upto101_7_2832 : allLt 2832 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2802 test101_7_2802
theorem test101_7_2832 : allLt 30 (fun i => Nat.beq (2832 + i) 2 || test101 7 (2832 + i)) = true := by
  decide +kernel
theorem upto101_7_2862 : allLt 2862 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2832 test101_7_2832
theorem test101_7_2862 : allLt 30 (fun i => Nat.beq (2862 + i) 2 || test101 7 (2862 + i)) = true := by
  decide +kernel
theorem upto101_7_2892 : allLt 2892 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2862 test101_7_2862
theorem test101_7_2892 : allLt 30 (fun i => Nat.beq (2892 + i) 2 || test101 7 (2892 + i)) = true := by
  decide +kernel
theorem upto101_7_2922 : allLt 2922 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2892 test101_7_2892
theorem test101_7_2922 : allLt 30 (fun i => Nat.beq (2922 + i) 2 || test101 7 (2922 + i)) = true := by
  decide +kernel
theorem upto101_7_2952 : allLt 2952 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2922 test101_7_2922
theorem test101_7_2952 : allLt 30 (fun i => Nat.beq (2952 + i) 2 || test101 7 (2952 + i)) = true := by
  decide +kernel
theorem upto101_7_2982 : allLt 2982 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2952 test101_7_2952
theorem test101_7_2982 : allLt 30 (fun i => Nat.beq (2982 + i) 2 || test101 7 (2982 + i)) = true := by
  decide +kernel
theorem upto101_7_3012 : allLt 3012 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_2982 test101_7_2982
theorem test101_7_3012 : allLt 30 (fun i => Nat.beq (3012 + i) 2 || test101 7 (3012 + i)) = true := by
  decide +kernel
theorem upto101_7_3042 : allLt 3042 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3012 test101_7_3012
theorem test101_7_3042 : allLt 30 (fun i => Nat.beq (3042 + i) 2 || test101 7 (3042 + i)) = true := by
  decide +kernel
theorem upto101_7_3072 : allLt 3072 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3042 test101_7_3042
theorem test101_7_3072 : allLt 30 (fun i => Nat.beq (3072 + i) 2 || test101 7 (3072 + i)) = true := by
  decide +kernel
theorem upto101_7_3102 : allLt 3102 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3072 test101_7_3072
theorem test101_7_3102 : allLt 30 (fun i => Nat.beq (3102 + i) 2 || test101 7 (3102 + i)) = true := by
  decide +kernel
theorem upto101_7_3132 : allLt 3132 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3102 test101_7_3102
theorem test101_7_3132 : allLt 30 (fun i => Nat.beq (3132 + i) 2 || test101 7 (3132 + i)) = true := by
  decide +kernel
theorem upto101_7_3162 : allLt 3162 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3132 test101_7_3132
theorem test101_7_3162 : allLt 30 (fun i => Nat.beq (3162 + i) 2 || test101 7 (3162 + i)) = true := by
  decide +kernel
theorem upto101_7_3192 : allLt 3192 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3162 test101_7_3162
theorem test101_7_3192 : allLt 30 (fun i => Nat.beq (3192 + i) 2 || test101 7 (3192 + i)) = true := by
  decide +kernel
theorem upto101_7_3222 : allLt 3222 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3192 test101_7_3192
theorem test101_7_3222 : allLt 30 (fun i => Nat.beq (3222 + i) 2 || test101 7 (3222 + i)) = true := by
  decide +kernel
theorem upto101_7_3252 : allLt 3252 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3222 test101_7_3222
theorem test101_7_3252 : allLt 30 (fun i => Nat.beq (3252 + i) 2 || test101 7 (3252 + i)) = true := by
  decide +kernel
theorem upto101_7_3282 : allLt 3282 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3252 test101_7_3252
theorem test101_7_3282 : allLt 30 (fun i => Nat.beq (3282 + i) 2 || test101 7 (3282 + i)) = true := by
  decide +kernel
theorem upto101_7_3312 : allLt 3312 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3282 test101_7_3282
theorem test101_7_3312 : allLt 30 (fun i => Nat.beq (3312 + i) 2 || test101 7 (3312 + i)) = true := by
  decide +kernel
theorem upto101_7_3342 : allLt 3342 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3312 test101_7_3312
theorem test101_7_3342 : allLt 30 (fun i => Nat.beq (3342 + i) 2 || test101 7 (3342 + i)) = true := by
  decide +kernel
theorem upto101_7_3372 : allLt 3372 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3342 test101_7_3342
theorem test101_7_3372 : allLt 30 (fun i => Nat.beq (3372 + i) 2 || test101 7 (3372 + i)) = true := by
  decide +kernel
theorem upto101_7_3402 : allLt 3402 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3372 test101_7_3372
theorem test101_7_3402 : allLt 30 (fun i => Nat.beq (3402 + i) 2 || test101 7 (3402 + i)) = true := by
  decide +kernel
theorem upto101_7_3432 : allLt 3432 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3402 test101_7_3402
theorem test101_7_3432 : allLt 30 (fun i => Nat.beq (3432 + i) 2 || test101 7 (3432 + i)) = true := by
  decide +kernel
theorem upto101_7_3462 : allLt 3462 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3432 test101_7_3432
theorem test101_7_3462 : allLt 30 (fun i => Nat.beq (3462 + i) 2 || test101 7 (3462 + i)) = true := by
  decide +kernel
theorem upto101_7_3492 : allLt 3492 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3462 test101_7_3462
theorem test101_7_3492 : allLt 30 (fun i => Nat.beq (3492 + i) 2 || test101 7 (3492 + i)) = true := by
  decide +kernel
theorem upto101_7_3522 : allLt 3522 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3492 test101_7_3492
theorem test101_7_3522 : allLt 30 (fun i => Nat.beq (3522 + i) 2 || test101 7 (3522 + i)) = true := by
  decide +kernel
theorem upto101_7_3552 : allLt 3552 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3522 test101_7_3522
theorem test101_7_3552 : allLt 30 (fun i => Nat.beq (3552 + i) 2 || test101 7 (3552 + i)) = true := by
  decide +kernel
theorem upto101_7_3582 : allLt 3582 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3552 test101_7_3552
theorem test101_7_3582 : allLt 30 (fun i => Nat.beq (3582 + i) 2 || test101 7 (3582 + i)) = true := by
  decide +kernel
theorem upto101_7_3612 : allLt 3612 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3582 test101_7_3582
theorem test101_7_3612 : allLt 30 (fun i => Nat.beq (3612 + i) 2 || test101 7 (3612 + i)) = true := by
  decide +kernel
theorem upto101_7_3642 : allLt 3642 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3612 test101_7_3612
theorem test101_7_3642 : allLt 30 (fun i => Nat.beq (3642 + i) 2 || test101 7 (3642 + i)) = true := by
  decide +kernel
theorem upto101_7_3672 : allLt 3672 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3642 test101_7_3642
theorem test101_7_3672 : allLt 30 (fun i => Nat.beq (3672 + i) 2 || test101 7 (3672 + i)) = true := by
  decide +kernel
theorem upto101_7_3702 : allLt 3702 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3672 test101_7_3672
theorem test101_7_3702 : allLt 30 (fun i => Nat.beq (3702 + i) 2 || test101 7 (3702 + i)) = true := by
  decide +kernel
theorem upto101_7_3732 : allLt 3732 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3702 test101_7_3702
theorem test101_7_3732 : allLt 30 (fun i => Nat.beq (3732 + i) 2 || test101 7 (3732 + i)) = true := by
  decide +kernel
theorem upto101_7_3762 : allLt 3762 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3732 test101_7_3732
theorem test101_7_3762 : allLt 30 (fun i => Nat.beq (3762 + i) 2 || test101 7 (3762 + i)) = true := by
  decide +kernel
theorem upto101_7_3792 : allLt 3792 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3762 test101_7_3762
theorem test101_7_3792 : allLt 30 (fun i => Nat.beq (3792 + i) 2 || test101 7 (3792 + i)) = true := by
  decide +kernel
theorem upto101_7_3822 : allLt 3822 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3792 test101_7_3792
theorem test101_7_3822 : allLt 30 (fun i => Nat.beq (3822 + i) 2 || test101 7 (3822 + i)) = true := by
  decide +kernel
theorem upto101_7_3852 : allLt 3852 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3822 test101_7_3822
theorem test101_7_3852 : allLt 30 (fun i => Nat.beq (3852 + i) 2 || test101 7 (3852 + i)) = true := by
  decide +kernel
theorem upto101_7_3882 : allLt 3882 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3852 test101_7_3852
theorem test101_7_3882 : allLt 30 (fun i => Nat.beq (3882 + i) 2 || test101 7 (3882 + i)) = true := by
  decide +kernel
theorem upto101_7_3912 : allLt 3912 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3882 test101_7_3882
theorem test101_7_3912 : allLt 30 (fun i => Nat.beq (3912 + i) 2 || test101 7 (3912 + i)) = true := by
  decide +kernel
theorem upto101_7_3942 : allLt 3942 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3912 test101_7_3912
theorem test101_7_3942 : allLt 30 (fun i => Nat.beq (3942 + i) 2 || test101 7 (3942 + i)) = true := by
  decide +kernel
theorem upto101_7_3972 : allLt 3972 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3942 test101_7_3942
theorem test101_7_3972 : allLt 30 (fun i => Nat.beq (3972 + i) 2 || test101 7 (3972 + i)) = true := by
  decide +kernel
theorem upto101_7_4002 : allLt 4002 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_3972 test101_7_3972
theorem test101_7_4002 : allLt 30 (fun i => Nat.beq (4002 + i) 2 || test101 7 (4002 + i)) = true := by
  decide +kernel
theorem upto101_7_4032 : allLt 4032 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4002 test101_7_4002
theorem test101_7_4032 : allLt 30 (fun i => Nat.beq (4032 + i) 2 || test101 7 (4032 + i)) = true := by
  decide +kernel
theorem upto101_7_4062 : allLt 4062 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4032 test101_7_4032
theorem test101_7_4062 : allLt 30 (fun i => Nat.beq (4062 + i) 2 || test101 7 (4062 + i)) = true := by
  decide +kernel
theorem upto101_7_4092 : allLt 4092 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4062 test101_7_4062
theorem test101_7_4092 : allLt 30 (fun i => Nat.beq (4092 + i) 2 || test101 7 (4092 + i)) = true := by
  decide +kernel
theorem upto101_7_4122 : allLt 4122 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4092 test101_7_4092
theorem test101_7_4122 : allLt 30 (fun i => Nat.beq (4122 + i) 2 || test101 7 (4122 + i)) = true := by
  decide +kernel
theorem upto101_7_4152 : allLt 4152 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4122 test101_7_4122
theorem test101_7_4152 : allLt 30 (fun i => Nat.beq (4152 + i) 2 || test101 7 (4152 + i)) = true := by
  decide +kernel
theorem upto101_7_4182 : allLt 4182 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4152 test101_7_4152
theorem test101_7_4182 : allLt 30 (fun i => Nat.beq (4182 + i) 2 || test101 7 (4182 + i)) = true := by
  decide +kernel
theorem upto101_7_4212 : allLt 4212 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4182 test101_7_4182
theorem test101_7_4212 : allLt 30 (fun i => Nat.beq (4212 + i) 2 || test101 7 (4212 + i)) = true := by
  decide +kernel
theorem upto101_7_4242 : allLt 4242 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4212 test101_7_4212
theorem test101_7_4242 : allLt 30 (fun i => Nat.beq (4242 + i) 2 || test101 7 (4242 + i)) = true := by
  decide +kernel
theorem upto101_7_4272 : allLt 4272 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4242 test101_7_4242
theorem test101_7_4272 : allLt 30 (fun i => Nat.beq (4272 + i) 2 || test101 7 (4272 + i)) = true := by
  decide +kernel
theorem upto101_7_4302 : allLt 4302 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4272 test101_7_4272
theorem test101_7_4302 : allLt 30 (fun i => Nat.beq (4302 + i) 2 || test101 7 (4302 + i)) = true := by
  decide +kernel
theorem upto101_7_4332 : allLt 4332 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4302 test101_7_4302
theorem test101_7_4332 : allLt 30 (fun i => Nat.beq (4332 + i) 2 || test101 7 (4332 + i)) = true := by
  decide +kernel
theorem upto101_7_4362 : allLt 4362 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4332 test101_7_4332
theorem test101_7_4362 : allLt 30 (fun i => Nat.beq (4362 + i) 2 || test101 7 (4362 + i)) = true := by
  decide +kernel
theorem upto101_7_4392 : allLt 4392 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4362 test101_7_4362
theorem test101_7_4392 : allLt 30 (fun i => Nat.beq (4392 + i) 2 || test101 7 (4392 + i)) = true := by
  decide +kernel
theorem upto101_7_4422 : allLt 4422 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4392 test101_7_4392
theorem test101_7_4422 : allLt 8 (fun i => Nat.beq (4422 + i) 2 || test101 7 (4422 + i)) = true := by
  decide +kernel
theorem upto101_7_4430 : allLt 4430 (fun i => Nat.beq i 2 || test101 7 i) = true :=
  allLt_glue _ rfl upto101_7_4422 test101_7_4422

theorem test101_7 : allLt (4429 + 1) (fun i => Nat.beq i 2 || test101 7 i) = true := upto101_7_4430

theorem not_homomesic101_len_7 {m : ℕ} (pat : Equiv.Perm (Fin 7)) (adj : Fin (7 - 1) → Bool)
    (hb : ∀ i : Fin (7 - 1), i.1 + 3 < 7 → adj i = true)
    (hx : adj ⟨7 - 3, by omega⟩ = false) (hy : adj ⟨7 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (7 + m)) => (occGen pat adj σ : ℤ)) := by
  rcases eq_or_ne m 2 with rfl | hm
  · intro hhom
    obtain ⟨h1, h2, h3⟩ := mask101_bits (by norm_num : 2 ≤ 5) pat adj hb hx hy hhom
    exact case7 pat adj (fun h => Bool.false_ne_true (h2.symm.trans h.2)) h3 h1 hhom
  · refine not_homomesic_of_tests101 (K := 5) (by omega) (by decide) cap101_7 (by decide +kernel)
      (fun h => ?_) pat adj hb hx hy
    have h1 := allLt_apply test101_7 m (Nat.lt_succ_of_le h)
    rw [Bool.or_eq_true] at h1
    exact h1.resolve_left fun h2 => hm (Nat.eq_of_beq_eq_true h2)

end LehmerHomomesy
