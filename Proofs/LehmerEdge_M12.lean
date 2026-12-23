import Proofs.LehmerEdge_Mask101

/-!
Length 12: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_12 : capOK 12 2284 = true := by decide +kernel

theorem upto101_12_95 : allLt 95 (test101 12) = true := by
  decide +kernel
theorem test101_12_95 : allLt 1 (fun i => test101 12 (95 + i)) = true := by
  decide +kernel
theorem upto101_12_96 : allLt 96 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_95 test101_12_95
theorem test101_12_96 : allLt 31 (fun i => test101 12 (96 + i)) = true := by
  decide +kernel
theorem upto101_12_127 : allLt 127 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_96 test101_12_96
theorem test101_12_127 : allLt 1 (fun i => test101 12 (127 + i)) = true := by
  decide +kernel
theorem upto101_12_128 : allLt 128 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_127 test101_12_127
theorem test101_12_128 : allLt 47 (fun i => test101 12 (128 + i)) = true := by
  decide +kernel
theorem upto101_12_175 : allLt 175 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_128 test101_12_128
theorem test101_12_175 : allLt 16 (fun i => test101 12 (175 + i)) = true := by
  decide +kernel
theorem upto101_12_191 : allLt 191 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_175 test101_12_175
theorem test101_12_191 : allLt 32 (fun i => test101 12 (191 + i)) = true := by
  decide +kernel
theorem upto101_12_223 : allLt 223 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_191 test101_12_191
theorem test101_12_223 : allLt 24 (fun i => test101 12 (223 + i)) = true := by
  decide +kernel
theorem upto101_12_247 : allLt 247 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_223 test101_12_223
theorem test101_12_247 : allLt 16 (fun i => test101 12 (247 + i)) = true := by
  decide +kernel
theorem upto101_12_263 : allLt 263 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_247 test101_12_247
theorem test101_12_263 : allLt 16 (fun i => test101 12 (263 + i)) = true := by
  decide +kernel
theorem upto101_12_279 : allLt 279 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_263 test101_12_263
theorem test101_12_279 : allLt 16 (fun i => test101 12 (279 + i)) = true := by
  decide +kernel
theorem upto101_12_295 : allLt 295 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_279 test101_12_279
theorem test101_12_295 : allLt 16 (fun i => test101 12 (295 + i)) = true := by
  decide +kernel
theorem upto101_12_311 : allLt 311 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_295 test101_12_295
theorem test101_12_311 : allLt 16 (fun i => test101 12 (311 + i)) = true := by
  decide +kernel
theorem upto101_12_327 : allLt 327 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_311 test101_12_311
theorem test101_12_327 : allLt 16 (fun i => test101 12 (327 + i)) = true := by
  decide +kernel
theorem upto101_12_343 : allLt 343 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_327 test101_12_327
theorem test101_12_343 : allLt 16 (fun i => test101 12 (343 + i)) = true := by
  decide +kernel
theorem upto101_12_359 : allLt 359 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_343 test101_12_343
theorem test101_12_359 : allLt 16 (fun i => test101 12 (359 + i)) = true := by
  decide +kernel
theorem upto101_12_375 : allLt 375 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_359 test101_12_359
theorem test101_12_375 : allLt 16 (fun i => test101 12 (375 + i)) = true := by
  decide +kernel
theorem upto101_12_391 : allLt 391 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_375 test101_12_375
theorem test101_12_391 : allLt 16 (fun i => test101 12 (391 + i)) = true := by
  decide +kernel
theorem upto101_12_407 : allLt 407 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_391 test101_12_391
theorem test101_12_407 : allLt 16 (fun i => test101 12 (407 + i)) = true := by
  decide +kernel
theorem upto101_12_423 : allLt 423 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_407 test101_12_407
theorem test101_12_423 : allLt 16 (fun i => test101 12 (423 + i)) = true := by
  decide +kernel
theorem upto101_12_439 : allLt 439 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_423 test101_12_423
theorem test101_12_439 : allLt 16 (fun i => test101 12 (439 + i)) = true := by
  decide +kernel
theorem upto101_12_455 : allLt 455 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_439 test101_12_439
theorem test101_12_455 : allLt 16 (fun i => test101 12 (455 + i)) = true := by
  decide +kernel
theorem upto101_12_471 : allLt 471 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_455 test101_12_455
theorem test101_12_471 : allLt 16 (fun i => test101 12 (471 + i)) = true := by
  decide +kernel
theorem upto101_12_487 : allLt 487 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_471 test101_12_471
theorem test101_12_487 : allLt 16 (fun i => test101 12 (487 + i)) = true := by
  decide +kernel
theorem upto101_12_503 : allLt 503 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_487 test101_12_487
theorem test101_12_503 : allLt 8 (fun i => test101 12 (503 + i)) = true := by
  decide +kernel
theorem upto101_12_511 : allLt 511 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_503 test101_12_503
theorem test101_12_511 : allLt 8 (fun i => test101 12 (511 + i)) = true := by
  decide +kernel
theorem upto101_12_519 : allLt 519 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_511 test101_12_511
theorem test101_12_519 : allLt 8 (fun i => test101 12 (519 + i)) = true := by
  decide +kernel
theorem upto101_12_527 : allLt 527 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_519 test101_12_519
theorem test101_12_527 : allLt 8 (fun i => test101 12 (527 + i)) = true := by
  decide +kernel
theorem upto101_12_535 : allLt 535 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_527 test101_12_527
theorem test101_12_535 : allLt 8 (fun i => test101 12 (535 + i)) = true := by
  decide +kernel
theorem upto101_12_543 : allLt 543 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_535 test101_12_535
theorem test101_12_543 : allLt 8 (fun i => test101 12 (543 + i)) = true := by
  decide +kernel
theorem upto101_12_551 : allLt 551 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_543 test101_12_543
theorem test101_12_551 : allLt 8 (fun i => test101 12 (551 + i)) = true := by
  decide +kernel
theorem upto101_12_559 : allLt 559 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_551 test101_12_551
theorem test101_12_559 : allLt 8 (fun i => test101 12 (559 + i)) = true := by
  decide +kernel
theorem upto101_12_567 : allLt 567 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_559 test101_12_559
theorem test101_12_567 : allLt 8 (fun i => test101 12 (567 + i)) = true := by
  decide +kernel
theorem upto101_12_575 : allLt 575 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_567 test101_12_567
theorem test101_12_575 : allLt 8 (fun i => test101 12 (575 + i)) = true := by
  decide +kernel
theorem upto101_12_583 : allLt 583 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_575 test101_12_575
theorem test101_12_583 : allLt 8 (fun i => test101 12 (583 + i)) = true := by
  decide +kernel
theorem upto101_12_591 : allLt 591 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_583 test101_12_583
theorem test101_12_591 : allLt 8 (fun i => test101 12 (591 + i)) = true := by
  decide +kernel
theorem upto101_12_599 : allLt 599 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_591 test101_12_591
theorem test101_12_599 : allLt 8 (fun i => test101 12 (599 + i)) = true := by
  decide +kernel
theorem upto101_12_607 : allLt 607 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_599 test101_12_599
theorem test101_12_607 : allLt 8 (fun i => test101 12 (607 + i)) = true := by
  decide +kernel
theorem upto101_12_615 : allLt 615 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_607 test101_12_607
theorem test101_12_615 : allLt 8 (fun i => test101 12 (615 + i)) = true := by
  decide +kernel
theorem upto101_12_623 : allLt 623 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_615 test101_12_615
theorem test101_12_623 : allLt 8 (fun i => test101 12 (623 + i)) = true := by
  decide +kernel
theorem upto101_12_631 : allLt 631 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_623 test101_12_623
theorem test101_12_631 : allLt 8 (fun i => test101 12 (631 + i)) = true := by
  decide +kernel
theorem upto101_12_639 : allLt 639 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_631 test101_12_631
theorem test101_12_639 : allLt 12 (fun i => test101 12 (639 + i)) = true := by
  decide +kernel
theorem upto101_12_651 : allLt 651 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_639 test101_12_639
theorem test101_12_651 : allLt 16 (fun i => test101 12 (651 + i)) = true := by
  decide +kernel
theorem upto101_12_667 : allLt 667 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_651 test101_12_651
theorem test101_12_667 : allLt 16 (fun i => test101 12 (667 + i)) = true := by
  decide +kernel
theorem upto101_12_683 : allLt 683 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_667 test101_12_667
theorem test101_12_683 : allLt 16 (fun i => test101 12 (683 + i)) = true := by
  decide +kernel
theorem upto101_12_699 : allLt 699 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_683 test101_12_683
theorem test101_12_699 : allLt 16 (fun i => test101 12 (699 + i)) = true := by
  decide +kernel
theorem upto101_12_715 : allLt 715 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_699 test101_12_699
theorem test101_12_715 : allLt 16 (fun i => test101 12 (715 + i)) = true := by
  decide +kernel
theorem upto101_12_731 : allLt 731 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_715 test101_12_715
theorem test101_12_731 : allLt 16 (fun i => test101 12 (731 + i)) = true := by
  decide +kernel
theorem upto101_12_747 : allLt 747 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_731 test101_12_731
theorem test101_12_747 : allLt 16 (fun i => test101 12 (747 + i)) = true := by
  decide +kernel
theorem upto101_12_763 : allLt 763 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_747 test101_12_747
theorem test101_12_763 : allLt 16 (fun i => test101 12 (763 + i)) = true := by
  decide +kernel
theorem upto101_12_779 : allLt 779 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_763 test101_12_763
theorem test101_12_779 : allLt 16 (fun i => test101 12 (779 + i)) = true := by
  decide +kernel
theorem upto101_12_795 : allLt 795 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_779 test101_12_779
theorem test101_12_795 : allLt 16 (fun i => test101 12 (795 + i)) = true := by
  decide +kernel
theorem upto101_12_811 : allLt 811 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_795 test101_12_795
theorem test101_12_811 : allLt 16 (fun i => test101 12 (811 + i)) = true := by
  decide +kernel
theorem upto101_12_827 : allLt 827 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_811 test101_12_811
theorem test101_12_827 : allLt 16 (fun i => test101 12 (827 + i)) = true := by
  decide +kernel
theorem upto101_12_843 : allLt 843 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_827 test101_12_827
theorem test101_12_843 : allLt 16 (fun i => test101 12 (843 + i)) = true := by
  decide +kernel
theorem upto101_12_859 : allLt 859 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_843 test101_12_843
theorem test101_12_859 : allLt 16 (fun i => test101 12 (859 + i)) = true := by
  decide +kernel
theorem upto101_12_875 : allLt 875 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_859 test101_12_859
theorem test101_12_875 : allLt 16 (fun i => test101 12 (875 + i)) = true := by
  decide +kernel
theorem upto101_12_891 : allLt 891 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_875 test101_12_875
theorem test101_12_891 : allLt 16 (fun i => test101 12 (891 + i)) = true := by
  decide +kernel
theorem upto101_12_907 : allLt 907 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_891 test101_12_891
theorem test101_12_907 : allLt 16 (fun i => test101 12 (907 + i)) = true := by
  decide +kernel
theorem upto101_12_923 : allLt 923 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_907 test101_12_907
theorem test101_12_923 : allLt 16 (fun i => test101 12 (923 + i)) = true := by
  decide +kernel
theorem upto101_12_939 : allLt 939 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_923 test101_12_923
theorem test101_12_939 : allLt 16 (fun i => test101 12 (939 + i)) = true := by
  decide +kernel
theorem upto101_12_955 : allLt 955 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_939 test101_12_939
theorem test101_12_955 : allLt 16 (fun i => test101 12 (955 + i)) = true := by
  decide +kernel
theorem upto101_12_971 : allLt 971 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_955 test101_12_955
theorem test101_12_971 : allLt 16 (fun i => test101 12 (971 + i)) = true := by
  decide +kernel
theorem upto101_12_987 : allLt 987 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_971 test101_12_971
theorem test101_12_987 : allLt 16 (fun i => test101 12 (987 + i)) = true := by
  decide +kernel
theorem upto101_12_1003 : allLt 1003 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_987 test101_12_987
theorem test101_12_1003 : allLt 12 (fun i => test101 12 (1003 + i)) = true := by
  decide +kernel
theorem upto101_12_1015 : allLt 1015 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1003 test101_12_1003
theorem test101_12_1015 : allLt 8 (fun i => test101 12 (1015 + i)) = true := by
  decide +kernel
theorem upto101_12_1023 : allLt 1023 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1015 test101_12_1015
theorem test101_12_1023 : allLt 8 (fun i => test101 12 (1023 + i)) = true := by
  decide +kernel
theorem upto101_12_1031 : allLt 1031 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1023 test101_12_1023
theorem test101_12_1031 : allLt 8 (fun i => test101 12 (1031 + i)) = true := by
  decide +kernel
theorem upto101_12_1039 : allLt 1039 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1031 test101_12_1031
theorem test101_12_1039 : allLt 8 (fun i => test101 12 (1039 + i)) = true := by
  decide +kernel
theorem upto101_12_1047 : allLt 1047 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1039 test101_12_1039
theorem test101_12_1047 : allLt 8 (fun i => test101 12 (1047 + i)) = true := by
  decide +kernel
theorem upto101_12_1055 : allLt 1055 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1047 test101_12_1047
theorem test101_12_1055 : allLt 8 (fun i => test101 12 (1055 + i)) = true := by
  decide +kernel
theorem upto101_12_1063 : allLt 1063 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1055 test101_12_1055
theorem test101_12_1063 : allLt 8 (fun i => test101 12 (1063 + i)) = true := by
  decide +kernel
theorem upto101_12_1071 : allLt 1071 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1063 test101_12_1063
theorem test101_12_1071 : allLt 8 (fun i => test101 12 (1071 + i)) = true := by
  decide +kernel
theorem upto101_12_1079 : allLt 1079 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1071 test101_12_1071
theorem test101_12_1079 : allLt 8 (fun i => test101 12 (1079 + i)) = true := by
  decide +kernel
theorem upto101_12_1087 : allLt 1087 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1079 test101_12_1079
theorem test101_12_1087 : allLt 8 (fun i => test101 12 (1087 + i)) = true := by
  decide +kernel
theorem upto101_12_1095 : allLt 1095 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1087 test101_12_1087
theorem test101_12_1095 : allLt 8 (fun i => test101 12 (1095 + i)) = true := by
  decide +kernel
theorem upto101_12_1103 : allLt 1103 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1095 test101_12_1095
theorem test101_12_1103 : allLt 8 (fun i => test101 12 (1103 + i)) = true := by
  decide +kernel
theorem upto101_12_1111 : allLt 1111 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1103 test101_12_1103
theorem test101_12_1111 : allLt 8 (fun i => test101 12 (1111 + i)) = true := by
  decide +kernel
theorem upto101_12_1119 : allLt 1119 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1111 test101_12_1111
theorem test101_12_1119 : allLt 8 (fun i => test101 12 (1119 + i)) = true := by
  decide +kernel
theorem upto101_12_1127 : allLt 1127 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1119 test101_12_1119
theorem test101_12_1127 : allLt 8 (fun i => test101 12 (1127 + i)) = true := by
  decide +kernel
theorem upto101_12_1135 : allLt 1135 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1127 test101_12_1127
theorem test101_12_1135 : allLt 8 (fun i => test101 12 (1135 + i)) = true := by
  decide +kernel
theorem upto101_12_1143 : allLt 1143 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1135 test101_12_1135
theorem test101_12_1143 : allLt 8 (fun i => test101 12 (1143 + i)) = true := by
  decide +kernel
theorem upto101_12_1151 : allLt 1151 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1143 test101_12_1143
theorem test101_12_1151 : allLt 8 (fun i => test101 12 (1151 + i)) = true := by
  decide +kernel
theorem upto101_12_1159 : allLt 1159 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1151 test101_12_1151
theorem test101_12_1159 : allLt 8 (fun i => test101 12 (1159 + i)) = true := by
  decide +kernel
theorem upto101_12_1167 : allLt 1167 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1159 test101_12_1159
theorem test101_12_1167 : allLt 8 (fun i => test101 12 (1167 + i)) = true := by
  decide +kernel
theorem upto101_12_1175 : allLt 1175 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1167 test101_12_1167
theorem test101_12_1175 : allLt 8 (fun i => test101 12 (1175 + i)) = true := by
  decide +kernel
theorem upto101_12_1183 : allLt 1183 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1175 test101_12_1175
theorem test101_12_1183 : allLt 8 (fun i => test101 12 (1183 + i)) = true := by
  decide +kernel
theorem upto101_12_1191 : allLt 1191 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1183 test101_12_1183
theorem test101_12_1191 : allLt 8 (fun i => test101 12 (1191 + i)) = true := by
  decide +kernel
theorem upto101_12_1199 : allLt 1199 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1191 test101_12_1191
theorem test101_12_1199 : allLt 8 (fun i => test101 12 (1199 + i)) = true := by
  decide +kernel
theorem upto101_12_1207 : allLt 1207 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1199 test101_12_1199
theorem test101_12_1207 : allLt 8 (fun i => test101 12 (1207 + i)) = true := by
  decide +kernel
theorem upto101_12_1215 : allLt 1215 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1207 test101_12_1207
theorem test101_12_1215 : allLt 8 (fun i => test101 12 (1215 + i)) = true := by
  decide +kernel
theorem upto101_12_1223 : allLt 1223 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1215 test101_12_1215
theorem test101_12_1223 : allLt 8 (fun i => test101 12 (1223 + i)) = true := by
  decide +kernel
theorem upto101_12_1231 : allLt 1231 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1223 test101_12_1223
theorem test101_12_1231 : allLt 8 (fun i => test101 12 (1231 + i)) = true := by
  decide +kernel
theorem upto101_12_1239 : allLt 1239 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1231 test101_12_1231
theorem test101_12_1239 : allLt 8 (fun i => test101 12 (1239 + i)) = true := by
  decide +kernel
theorem upto101_12_1247 : allLt 1247 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1239 test101_12_1239
theorem test101_12_1247 : allLt 8 (fun i => test101 12 (1247 + i)) = true := by
  decide +kernel
theorem upto101_12_1255 : allLt 1255 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1247 test101_12_1247
theorem test101_12_1255 : allLt 8 (fun i => test101 12 (1255 + i)) = true := by
  decide +kernel
theorem upto101_12_1263 : allLt 1263 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1255 test101_12_1255
theorem test101_12_1263 : allLt 8 (fun i => test101 12 (1263 + i)) = true := by
  decide +kernel
theorem upto101_12_1271 : allLt 1271 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1263 test101_12_1263
theorem test101_12_1271 : allLt 8 (fun i => test101 12 (1271 + i)) = true := by
  decide +kernel
theorem upto101_12_1279 : allLt 1279 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1271 test101_12_1271
theorem test101_12_1279 : allLt 8 (fun i => test101 12 (1279 + i)) = true := by
  decide +kernel
theorem upto101_12_1287 : allLt 1287 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1279 test101_12_1279
theorem test101_12_1287 : allLt 8 (fun i => test101 12 (1287 + i)) = true := by
  decide +kernel
theorem upto101_12_1295 : allLt 1295 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1287 test101_12_1287
theorem test101_12_1295 : allLt 8 (fun i => test101 12 (1295 + i)) = true := by
  decide +kernel
theorem upto101_12_1303 : allLt 1303 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1295 test101_12_1295
theorem test101_12_1303 : allLt 8 (fun i => test101 12 (1303 + i)) = true := by
  decide +kernel
theorem upto101_12_1311 : allLt 1311 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1303 test101_12_1303
theorem test101_12_1311 : allLt 8 (fun i => test101 12 (1311 + i)) = true := by
  decide +kernel
theorem upto101_12_1319 : allLt 1319 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1311 test101_12_1311
theorem test101_12_1319 : allLt 8 (fun i => test101 12 (1319 + i)) = true := by
  decide +kernel
theorem upto101_12_1327 : allLt 1327 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1319 test101_12_1319
theorem test101_12_1327 : allLt 8 (fun i => test101 12 (1327 + i)) = true := by
  decide +kernel
theorem upto101_12_1335 : allLt 1335 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1327 test101_12_1327
theorem test101_12_1335 : allLt 8 (fun i => test101 12 (1335 + i)) = true := by
  decide +kernel
theorem upto101_12_1343 : allLt 1343 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1335 test101_12_1335
theorem test101_12_1343 : allLt 8 (fun i => test101 12 (1343 + i)) = true := by
  decide +kernel
theorem upto101_12_1351 : allLt 1351 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1343 test101_12_1343
theorem test101_12_1351 : allLt 8 (fun i => test101 12 (1351 + i)) = true := by
  decide +kernel
theorem upto101_12_1359 : allLt 1359 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1351 test101_12_1351
theorem test101_12_1359 : allLt 8 (fun i => test101 12 (1359 + i)) = true := by
  decide +kernel
theorem upto101_12_1367 : allLt 1367 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1359 test101_12_1359
theorem test101_12_1367 : allLt 8 (fun i => test101 12 (1367 + i)) = true := by
  decide +kernel
theorem upto101_12_1375 : allLt 1375 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1367 test101_12_1367
theorem test101_12_1375 : allLt 8 (fun i => test101 12 (1375 + i)) = true := by
  decide +kernel
theorem upto101_12_1383 : allLt 1383 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1375 test101_12_1375
theorem test101_12_1383 : allLt 8 (fun i => test101 12 (1383 + i)) = true := by
  decide +kernel
theorem upto101_12_1391 : allLt 1391 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1383 test101_12_1383
theorem test101_12_1391 : allLt 8 (fun i => test101 12 (1391 + i)) = true := by
  decide +kernel
theorem upto101_12_1399 : allLt 1399 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1391 test101_12_1391
theorem test101_12_1399 : allLt 8 (fun i => test101 12 (1399 + i)) = true := by
  decide +kernel
theorem upto101_12_1407 : allLt 1407 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1399 test101_12_1399
theorem test101_12_1407 : allLt 8 (fun i => test101 12 (1407 + i)) = true := by
  decide +kernel
theorem upto101_12_1415 : allLt 1415 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1407 test101_12_1407
theorem test101_12_1415 : allLt 8 (fun i => test101 12 (1415 + i)) = true := by
  decide +kernel
theorem upto101_12_1423 : allLt 1423 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1415 test101_12_1415
theorem test101_12_1423 : allLt 8 (fun i => test101 12 (1423 + i)) = true := by
  decide +kernel
theorem upto101_12_1431 : allLt 1431 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1423 test101_12_1423
theorem test101_12_1431 : allLt 8 (fun i => test101 12 (1431 + i)) = true := by
  decide +kernel
theorem upto101_12_1439 : allLt 1439 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1431 test101_12_1431
theorem test101_12_1439 : allLt 8 (fun i => test101 12 (1439 + i)) = true := by
  decide +kernel
theorem upto101_12_1447 : allLt 1447 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1439 test101_12_1439
theorem test101_12_1447 : allLt 8 (fun i => test101 12 (1447 + i)) = true := by
  decide +kernel
theorem upto101_12_1455 : allLt 1455 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1447 test101_12_1447
theorem test101_12_1455 : allLt 8 (fun i => test101 12 (1455 + i)) = true := by
  decide +kernel
theorem upto101_12_1463 : allLt 1463 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1455 test101_12_1455
theorem test101_12_1463 : allLt 8 (fun i => test101 12 (1463 + i)) = true := by
  decide +kernel
theorem upto101_12_1471 : allLt 1471 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1463 test101_12_1463
theorem test101_12_1471 : allLt 8 (fun i => test101 12 (1471 + i)) = true := by
  decide +kernel
theorem upto101_12_1479 : allLt 1479 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1471 test101_12_1471
theorem test101_12_1479 : allLt 8 (fun i => test101 12 (1479 + i)) = true := by
  decide +kernel
theorem upto101_12_1487 : allLt 1487 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1479 test101_12_1479
theorem test101_12_1487 : allLt 8 (fun i => test101 12 (1487 + i)) = true := by
  decide +kernel
theorem upto101_12_1495 : allLt 1495 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1487 test101_12_1487
theorem test101_12_1495 : allLt 8 (fun i => test101 12 (1495 + i)) = true := by
  decide +kernel
theorem upto101_12_1503 : allLt 1503 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1495 test101_12_1495
theorem test101_12_1503 : allLt 8 (fun i => test101 12 (1503 + i)) = true := by
  decide +kernel
theorem upto101_12_1511 : allLt 1511 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1503 test101_12_1503
theorem test101_12_1511 : allLt 8 (fun i => test101 12 (1511 + i)) = true := by
  decide +kernel
theorem upto101_12_1519 : allLt 1519 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1511 test101_12_1511
theorem test101_12_1519 : allLt 8 (fun i => test101 12 (1519 + i)) = true := by
  decide +kernel
theorem upto101_12_1527 : allLt 1527 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1519 test101_12_1519
theorem test101_12_1527 : allLt 8 (fun i => test101 12 (1527 + i)) = true := by
  decide +kernel
theorem upto101_12_1535 : allLt 1535 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1527 test101_12_1527
theorem test101_12_1535 : allLt 8 (fun i => test101 12 (1535 + i)) = true := by
  decide +kernel
theorem upto101_12_1543 : allLt 1543 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1535 test101_12_1535
theorem test101_12_1543 : allLt 8 (fun i => test101 12 (1543 + i)) = true := by
  decide +kernel
theorem upto101_12_1551 : allLt 1551 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1543 test101_12_1543
theorem test101_12_1551 : allLt 8 (fun i => test101 12 (1551 + i)) = true := by
  decide +kernel
theorem upto101_12_1559 : allLt 1559 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1551 test101_12_1551
theorem test101_12_1559 : allLt 8 (fun i => test101 12 (1559 + i)) = true := by
  decide +kernel
theorem upto101_12_1567 : allLt 1567 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1559 test101_12_1559
theorem test101_12_1567 : allLt 8 (fun i => test101 12 (1567 + i)) = true := by
  decide +kernel
theorem upto101_12_1575 : allLt 1575 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1567 test101_12_1567
theorem test101_12_1575 : allLt 8 (fun i => test101 12 (1575 + i)) = true := by
  decide +kernel
theorem upto101_12_1583 : allLt 1583 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1575 test101_12_1575
theorem test101_12_1583 : allLt 8 (fun i => test101 12 (1583 + i)) = true := by
  decide +kernel
theorem upto101_12_1591 : allLt 1591 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1583 test101_12_1583
theorem test101_12_1591 : allLt 8 (fun i => test101 12 (1591 + i)) = true := by
  decide +kernel
theorem upto101_12_1599 : allLt 1599 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1591 test101_12_1591
theorem test101_12_1599 : allLt 8 (fun i => test101 12 (1599 + i)) = true := by
  decide +kernel
theorem upto101_12_1607 : allLt 1607 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1599 test101_12_1599
theorem test101_12_1607 : allLt 8 (fun i => test101 12 (1607 + i)) = true := by
  decide +kernel
theorem upto101_12_1615 : allLt 1615 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1607 test101_12_1607
theorem test101_12_1615 : allLt 8 (fun i => test101 12 (1615 + i)) = true := by
  decide +kernel
theorem upto101_12_1623 : allLt 1623 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1615 test101_12_1615
theorem test101_12_1623 : allLt 8 (fun i => test101 12 (1623 + i)) = true := by
  decide +kernel
theorem upto101_12_1631 : allLt 1631 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1623 test101_12_1623
theorem test101_12_1631 : allLt 8 (fun i => test101 12 (1631 + i)) = true := by
  decide +kernel
theorem upto101_12_1639 : allLt 1639 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1631 test101_12_1631
theorem test101_12_1639 : allLt 8 (fun i => test101 12 (1639 + i)) = true := by
  decide +kernel
theorem upto101_12_1647 : allLt 1647 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1639 test101_12_1639
theorem test101_12_1647 : allLt 8 (fun i => test101 12 (1647 + i)) = true := by
  decide +kernel
theorem upto101_12_1655 : allLt 1655 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1647 test101_12_1647
theorem test101_12_1655 : allLt 8 (fun i => test101 12 (1655 + i)) = true := by
  decide +kernel
theorem upto101_12_1663 : allLt 1663 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1655 test101_12_1655
theorem test101_12_1663 : allLt 8 (fun i => test101 12 (1663 + i)) = true := by
  decide +kernel
theorem upto101_12_1671 : allLt 1671 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1663 test101_12_1663
theorem test101_12_1671 : allLt 8 (fun i => test101 12 (1671 + i)) = true := by
  decide +kernel
theorem upto101_12_1679 : allLt 1679 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1671 test101_12_1671
theorem test101_12_1679 : allLt 8 (fun i => test101 12 (1679 + i)) = true := by
  decide +kernel
theorem upto101_12_1687 : allLt 1687 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1679 test101_12_1679
theorem test101_12_1687 : allLt 8 (fun i => test101 12 (1687 + i)) = true := by
  decide +kernel
theorem upto101_12_1695 : allLt 1695 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1687 test101_12_1687
theorem test101_12_1695 : allLt 8 (fun i => test101 12 (1695 + i)) = true := by
  decide +kernel
theorem upto101_12_1703 : allLt 1703 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1695 test101_12_1695
theorem test101_12_1703 : allLt 8 (fun i => test101 12 (1703 + i)) = true := by
  decide +kernel
theorem upto101_12_1711 : allLt 1711 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1703 test101_12_1703
theorem test101_12_1711 : allLt 8 (fun i => test101 12 (1711 + i)) = true := by
  decide +kernel
theorem upto101_12_1719 : allLt 1719 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1711 test101_12_1711
theorem test101_12_1719 : allLt 8 (fun i => test101 12 (1719 + i)) = true := by
  decide +kernel
theorem upto101_12_1727 : allLt 1727 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1719 test101_12_1719
theorem test101_12_1727 : allLt 8 (fun i => test101 12 (1727 + i)) = true := by
  decide +kernel
theorem upto101_12_1735 : allLt 1735 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1727 test101_12_1727
theorem test101_12_1735 : allLt 8 (fun i => test101 12 (1735 + i)) = true := by
  decide +kernel
theorem upto101_12_1743 : allLt 1743 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1735 test101_12_1735
theorem test101_12_1743 : allLt 8 (fun i => test101 12 (1743 + i)) = true := by
  decide +kernel
theorem upto101_12_1751 : allLt 1751 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1743 test101_12_1743
theorem test101_12_1751 : allLt 8 (fun i => test101 12 (1751 + i)) = true := by
  decide +kernel
theorem upto101_12_1759 : allLt 1759 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1751 test101_12_1751
theorem test101_12_1759 : allLt 8 (fun i => test101 12 (1759 + i)) = true := by
  decide +kernel
theorem upto101_12_1767 : allLt 1767 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1759 test101_12_1759
theorem test101_12_1767 : allLt 8 (fun i => test101 12 (1767 + i)) = true := by
  decide +kernel
theorem upto101_12_1775 : allLt 1775 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1767 test101_12_1767
theorem test101_12_1775 : allLt 8 (fun i => test101 12 (1775 + i)) = true := by
  decide +kernel
theorem upto101_12_1783 : allLt 1783 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1775 test101_12_1775
theorem test101_12_1783 : allLt 8 (fun i => test101 12 (1783 + i)) = true := by
  decide +kernel
theorem upto101_12_1791 : allLt 1791 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1783 test101_12_1783
theorem test101_12_1791 : allLt 8 (fun i => test101 12 (1791 + i)) = true := by
  decide +kernel
theorem upto101_12_1799 : allLt 1799 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1791 test101_12_1791
theorem test101_12_1799 : allLt 8 (fun i => test101 12 (1799 + i)) = true := by
  decide +kernel
theorem upto101_12_1807 : allLt 1807 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1799 test101_12_1799
theorem test101_12_1807 : allLt 8 (fun i => test101 12 (1807 + i)) = true := by
  decide +kernel
theorem upto101_12_1815 : allLt 1815 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1807 test101_12_1807
theorem test101_12_1815 : allLt 8 (fun i => test101 12 (1815 + i)) = true := by
  decide +kernel
theorem upto101_12_1823 : allLt 1823 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1815 test101_12_1815
theorem test101_12_1823 : allLt 8 (fun i => test101 12 (1823 + i)) = true := by
  decide +kernel
theorem upto101_12_1831 : allLt 1831 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1823 test101_12_1823
theorem test101_12_1831 : allLt 8 (fun i => test101 12 (1831 + i)) = true := by
  decide +kernel
theorem upto101_12_1839 : allLt 1839 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1831 test101_12_1831
theorem test101_12_1839 : allLt 8 (fun i => test101 12 (1839 + i)) = true := by
  decide +kernel
theorem upto101_12_1847 : allLt 1847 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1839 test101_12_1839
theorem test101_12_1847 : allLt 8 (fun i => test101 12 (1847 + i)) = true := by
  decide +kernel
theorem upto101_12_1855 : allLt 1855 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1847 test101_12_1847
theorem test101_12_1855 : allLt 8 (fun i => test101 12 (1855 + i)) = true := by
  decide +kernel
theorem upto101_12_1863 : allLt 1863 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1855 test101_12_1855
theorem test101_12_1863 : allLt 8 (fun i => test101 12 (1863 + i)) = true := by
  decide +kernel
theorem upto101_12_1871 : allLt 1871 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1863 test101_12_1863
theorem test101_12_1871 : allLt 8 (fun i => test101 12 (1871 + i)) = true := by
  decide +kernel
theorem upto101_12_1879 : allLt 1879 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1871 test101_12_1871
theorem test101_12_1879 : allLt 8 (fun i => test101 12 (1879 + i)) = true := by
  decide +kernel
theorem upto101_12_1887 : allLt 1887 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1879 test101_12_1879
theorem test101_12_1887 : allLt 8 (fun i => test101 12 (1887 + i)) = true := by
  decide +kernel
theorem upto101_12_1895 : allLt 1895 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1887 test101_12_1887
theorem test101_12_1895 : allLt 8 (fun i => test101 12 (1895 + i)) = true := by
  decide +kernel
theorem upto101_12_1903 : allLt 1903 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1895 test101_12_1895
theorem test101_12_1903 : allLt 8 (fun i => test101 12 (1903 + i)) = true := by
  decide +kernel
theorem upto101_12_1911 : allLt 1911 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1903 test101_12_1903
theorem test101_12_1911 : allLt 8 (fun i => test101 12 (1911 + i)) = true := by
  decide +kernel
theorem upto101_12_1919 : allLt 1919 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1911 test101_12_1911
theorem test101_12_1919 : allLt 8 (fun i => test101 12 (1919 + i)) = true := by
  decide +kernel
theorem upto101_12_1927 : allLt 1927 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1919 test101_12_1919
theorem test101_12_1927 : allLt 8 (fun i => test101 12 (1927 + i)) = true := by
  decide +kernel
theorem upto101_12_1935 : allLt 1935 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1927 test101_12_1927
theorem test101_12_1935 : allLt 8 (fun i => test101 12 (1935 + i)) = true := by
  decide +kernel
theorem upto101_12_1943 : allLt 1943 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1935 test101_12_1935
theorem test101_12_1943 : allLt 8 (fun i => test101 12 (1943 + i)) = true := by
  decide +kernel
theorem upto101_12_1951 : allLt 1951 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1943 test101_12_1943
theorem test101_12_1951 : allLt 8 (fun i => test101 12 (1951 + i)) = true := by
  decide +kernel
theorem upto101_12_1959 : allLt 1959 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1951 test101_12_1951
theorem test101_12_1959 : allLt 8 (fun i => test101 12 (1959 + i)) = true := by
  decide +kernel
theorem upto101_12_1967 : allLt 1967 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1959 test101_12_1959
theorem test101_12_1967 : allLt 8 (fun i => test101 12 (1967 + i)) = true := by
  decide +kernel
theorem upto101_12_1975 : allLt 1975 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1967 test101_12_1967
theorem test101_12_1975 : allLt 8 (fun i => test101 12 (1975 + i)) = true := by
  decide +kernel
theorem upto101_12_1983 : allLt 1983 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1975 test101_12_1975
theorem test101_12_1983 : allLt 8 (fun i => test101 12 (1983 + i)) = true := by
  decide +kernel
theorem upto101_12_1991 : allLt 1991 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1983 test101_12_1983
theorem test101_12_1991 : allLt 8 (fun i => test101 12 (1991 + i)) = true := by
  decide +kernel
theorem upto101_12_1999 : allLt 1999 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1991 test101_12_1991
theorem test101_12_1999 : allLt 8 (fun i => test101 12 (1999 + i)) = true := by
  decide +kernel
theorem upto101_12_2007 : allLt 2007 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_1999 test101_12_1999
theorem test101_12_2007 : allLt 8 (fun i => test101 12 (2007 + i)) = true := by
  decide +kernel
theorem upto101_12_2015 : allLt 2015 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2007 test101_12_2007
theorem test101_12_2015 : allLt 8 (fun i => test101 12 (2015 + i)) = true := by
  decide +kernel
theorem upto101_12_2023 : allLt 2023 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2015 test101_12_2015
theorem test101_12_2023 : allLt 8 (fun i => test101 12 (2023 + i)) = true := by
  decide +kernel
theorem upto101_12_2031 : allLt 2031 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2023 test101_12_2023
theorem test101_12_2031 : allLt 8 (fun i => test101 12 (2031 + i)) = true := by
  decide +kernel
theorem upto101_12_2039 : allLt 2039 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2031 test101_12_2031
theorem test101_12_2039 : allLt 8 (fun i => test101 12 (2039 + i)) = true := by
  decide +kernel
theorem upto101_12_2047 : allLt 2047 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2039 test101_12_2039
theorem test101_12_2047 : allLt 8 (fun i => test101 12 (2047 + i)) = true := by
  decide +kernel
theorem upto101_12_2055 : allLt 2055 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2047 test101_12_2047
theorem test101_12_2055 : allLt 8 (fun i => test101 12 (2055 + i)) = true := by
  decide +kernel
theorem upto101_12_2063 : allLt 2063 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2055 test101_12_2055
theorem test101_12_2063 : allLt 8 (fun i => test101 12 (2063 + i)) = true := by
  decide +kernel
theorem upto101_12_2071 : allLt 2071 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2063 test101_12_2063
theorem test101_12_2071 : allLt 8 (fun i => test101 12 (2071 + i)) = true := by
  decide +kernel
theorem upto101_12_2079 : allLt 2079 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2071 test101_12_2071
theorem test101_12_2079 : allLt 8 (fun i => test101 12 (2079 + i)) = true := by
  decide +kernel
theorem upto101_12_2087 : allLt 2087 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2079 test101_12_2079
theorem test101_12_2087 : allLt 8 (fun i => test101 12 (2087 + i)) = true := by
  decide +kernel
theorem upto101_12_2095 : allLt 2095 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2087 test101_12_2087
theorem test101_12_2095 : allLt 8 (fun i => test101 12 (2095 + i)) = true := by
  decide +kernel
theorem upto101_12_2103 : allLt 2103 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2095 test101_12_2095
theorem test101_12_2103 : allLt 8 (fun i => test101 12 (2103 + i)) = true := by
  decide +kernel
theorem upto101_12_2111 : allLt 2111 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2103 test101_12_2103
theorem test101_12_2111 : allLt 8 (fun i => test101 12 (2111 + i)) = true := by
  decide +kernel
theorem upto101_12_2119 : allLt 2119 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2111 test101_12_2111
theorem test101_12_2119 : allLt 8 (fun i => test101 12 (2119 + i)) = true := by
  decide +kernel
theorem upto101_12_2127 : allLt 2127 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2119 test101_12_2119
theorem test101_12_2127 : allLt 8 (fun i => test101 12 (2127 + i)) = true := by
  decide +kernel
theorem upto101_12_2135 : allLt 2135 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2127 test101_12_2127
theorem test101_12_2135 : allLt 8 (fun i => test101 12 (2135 + i)) = true := by
  decide +kernel
theorem upto101_12_2143 : allLt 2143 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2135 test101_12_2135
theorem test101_12_2143 : allLt 8 (fun i => test101 12 (2143 + i)) = true := by
  decide +kernel
theorem upto101_12_2151 : allLt 2151 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2143 test101_12_2143
theorem test101_12_2151 : allLt 8 (fun i => test101 12 (2151 + i)) = true := by
  decide +kernel
theorem upto101_12_2159 : allLt 2159 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2151 test101_12_2151
theorem test101_12_2159 : allLt 8 (fun i => test101 12 (2159 + i)) = true := by
  decide +kernel
theorem upto101_12_2167 : allLt 2167 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2159 test101_12_2159
theorem test101_12_2167 : allLt 8 (fun i => test101 12 (2167 + i)) = true := by
  decide +kernel
theorem upto101_12_2175 : allLt 2175 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2167 test101_12_2167
theorem test101_12_2175 : allLt 8 (fun i => test101 12 (2175 + i)) = true := by
  decide +kernel
theorem upto101_12_2183 : allLt 2183 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2175 test101_12_2175
theorem test101_12_2183 : allLt 8 (fun i => test101 12 (2183 + i)) = true := by
  decide +kernel
theorem upto101_12_2191 : allLt 2191 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2183 test101_12_2183
theorem test101_12_2191 : allLt 8 (fun i => test101 12 (2191 + i)) = true := by
  decide +kernel
theorem upto101_12_2199 : allLt 2199 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2191 test101_12_2191
theorem test101_12_2199 : allLt 8 (fun i => test101 12 (2199 + i)) = true := by
  decide +kernel
theorem upto101_12_2207 : allLt 2207 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2199 test101_12_2199
theorem test101_12_2207 : allLt 8 (fun i => test101 12 (2207 + i)) = true := by
  decide +kernel
theorem upto101_12_2215 : allLt 2215 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2207 test101_12_2207
theorem test101_12_2215 : allLt 8 (fun i => test101 12 (2215 + i)) = true := by
  decide +kernel
theorem upto101_12_2223 : allLt 2223 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2215 test101_12_2215
theorem test101_12_2223 : allLt 8 (fun i => test101 12 (2223 + i)) = true := by
  decide +kernel
theorem upto101_12_2231 : allLt 2231 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2223 test101_12_2223
theorem test101_12_2231 : allLt 8 (fun i => test101 12 (2231 + i)) = true := by
  decide +kernel
theorem upto101_12_2239 : allLt 2239 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2231 test101_12_2231
theorem test101_12_2239 : allLt 8 (fun i => test101 12 (2239 + i)) = true := by
  decide +kernel
theorem upto101_12_2247 : allLt 2247 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2239 test101_12_2239
theorem test101_12_2247 : allLt 8 (fun i => test101 12 (2247 + i)) = true := by
  decide +kernel
theorem upto101_12_2255 : allLt 2255 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2247 test101_12_2247
theorem test101_12_2255 : allLt 8 (fun i => test101 12 (2255 + i)) = true := by
  decide +kernel
theorem upto101_12_2263 : allLt 2263 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2255 test101_12_2255
theorem test101_12_2263 : allLt 8 (fun i => test101 12 (2263 + i)) = true := by
  decide +kernel
theorem upto101_12_2271 : allLt 2271 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2263 test101_12_2263
theorem test101_12_2271 : allLt 8 (fun i => test101 12 (2271 + i)) = true := by
  decide +kernel
theorem upto101_12_2279 : allLt 2279 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2271 test101_12_2271
theorem test101_12_2279 : allLt 6 (fun i => test101 12 (2279 + i)) = true := by
  decide +kernel
theorem upto101_12_2285 : allLt 2285 (test101 12) = true :=
  allLt_glue _ rfl upto101_12_2279 test101_12_2279

theorem test101_12 : allLt (2284 + 1) (test101 12) = true := upto101_12_2285

theorem not_homomesic101_len_12 {m : ℕ} (pat : Equiv.Perm (Fin 12)) (adj : Fin (12 - 1) → Bool)
    (hb : ∀ i : Fin (12 - 1), i.1 + 3 < 12 → adj i = true)
    (hx : adj ⟨12 - 3, by omega⟩ = false) (hy : adj ⟨12 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (12 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 10) (by omega) (by decide) cap101_12 (by decide +kernel)
    (fun h => allLt_apply test101_12 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
