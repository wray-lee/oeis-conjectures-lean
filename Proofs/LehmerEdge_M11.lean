import Proofs.LehmerEdge_Mask101

/-!
Length 11: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_11 : capOK 11 685 = true := by decide +kernel

theorem upto101_11_46 : allLt 46 (test101 11) = true := by
  decide +kernel
theorem test101_11_46 : allLt 1 (fun i => test101 11 (46 + i)) = true := by
  decide +kernel
theorem upto101_11_47 : allLt 47 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_46 test101_11_46
theorem test101_11_47 : allLt 15 (fun i => test101 11 (47 + i)) = true := by
  decide +kernel
theorem upto101_11_62 : allLt 62 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_47 test101_11_47
theorem test101_11_62 : allLt 1 (fun i => test101 11 (62 + i)) = true := by
  decide +kernel
theorem upto101_11_63 : allLt 63 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_62 test101_11_62
theorem test101_11_63 : allLt 7 (fun i => test101 11 (63 + i)) = true := by
  decide +kernel
theorem upto101_11_70 : allLt 70 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_63 test101_11_63
theorem test101_11_70 : allLt 1 (fun i => test101 11 (70 + i)) = true := by
  decide +kernel
theorem upto101_11_71 : allLt 71 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_70 test101_11_70
theorem test101_11_71 : allLt 7 (fun i => test101 11 (71 + i)) = true := by
  decide +kernel
theorem upto101_11_78 : allLt 78 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_71 test101_11_71
theorem test101_11_78 : allLt 1 (fun i => test101 11 (78 + i)) = true := by
  decide +kernel
theorem upto101_11_79 : allLt 79 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_78 test101_11_78
theorem test101_11_79 : allLt 7 (fun i => test101 11 (79 + i)) = true := by
  decide +kernel
theorem upto101_11_86 : allLt 86 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_79 test101_11_79
theorem test101_11_86 : allLt 1 (fun i => test101 11 (86 + i)) = true := by
  decide +kernel
theorem upto101_11_87 : allLt 87 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_86 test101_11_86
theorem test101_11_87 : allLt 15 (fun i => test101 11 (87 + i)) = true := by
  decide +kernel
theorem upto101_11_102 : allLt 102 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_87 test101_11_87
theorem test101_11_102 : allLt 8 (fun i => test101 11 (102 + i)) = true := by
  decide +kernel
theorem upto101_11_110 : allLt 110 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_102 test101_11_102
theorem test101_11_110 : allLt 8 (fun i => test101 11 (110 + i)) = true := by
  decide +kernel
theorem upto101_11_118 : allLt 118 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_110 test101_11_110
theorem test101_11_118 : allLt 4 (fun i => test101 11 (118 + i)) = true := by
  decide +kernel
theorem upto101_11_122 : allLt 122 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_118 test101_11_118
theorem test101_11_122 : allLt 4 (fun i => test101 11 (122 + i)) = true := by
  decide +kernel
theorem upto101_11_126 : allLt 126 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_122 test101_11_122
theorem test101_11_126 : allLt 4 (fun i => test101 11 (126 + i)) = true := by
  decide +kernel
theorem upto101_11_130 : allLt 130 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_126 test101_11_126
theorem test101_11_130 : allLt 4 (fun i => test101 11 (130 + i)) = true := by
  decide +kernel
theorem upto101_11_134 : allLt 134 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_130 test101_11_130
theorem test101_11_134 : allLt 4 (fun i => test101 11 (134 + i)) = true := by
  decide +kernel
theorem upto101_11_138 : allLt 138 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_134 test101_11_134
theorem test101_11_138 : allLt 4 (fun i => test101 11 (138 + i)) = true := by
  decide +kernel
theorem upto101_11_142 : allLt 142 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_138 test101_11_138
theorem test101_11_142 : allLt 4 (fun i => test101 11 (142 + i)) = true := by
  decide +kernel
theorem upto101_11_146 : allLt 146 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_142 test101_11_142
theorem test101_11_146 : allLt 4 (fun i => test101 11 (146 + i)) = true := by
  decide +kernel
theorem upto101_11_150 : allLt 150 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_146 test101_11_146
theorem test101_11_150 : allLt 4 (fun i => test101 11 (150 + i)) = true := by
  decide +kernel
theorem upto101_11_154 : allLt 154 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_150 test101_11_150
theorem test101_11_154 : allLt 4 (fun i => test101 11 (154 + i)) = true := by
  decide +kernel
theorem upto101_11_158 : allLt 158 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_154 test101_11_154
theorem test101_11_158 : allLt 4 (fun i => test101 11 (158 + i)) = true := by
  decide +kernel
theorem upto101_11_162 : allLt 162 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_158 test101_11_158
theorem test101_11_162 : allLt 4 (fun i => test101 11 (162 + i)) = true := by
  decide +kernel
theorem upto101_11_166 : allLt 166 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_162 test101_11_162
theorem test101_11_166 : allLt 4 (fun i => test101 11 (166 + i)) = true := by
  decide +kernel
theorem upto101_11_170 : allLt 170 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_166 test101_11_166
theorem test101_11_170 : allLt 4 (fun i => test101 11 (170 + i)) = true := by
  decide +kernel
theorem upto101_11_174 : allLt 174 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_170 test101_11_170
theorem test101_11_174 : allLt 4 (fun i => test101 11 (174 + i)) = true := by
  decide +kernel
theorem upto101_11_178 : allLt 178 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_174 test101_11_174
theorem test101_11_178 : allLt 4 (fun i => test101 11 (178 + i)) = true := by
  decide +kernel
theorem upto101_11_182 : allLt 182 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_178 test101_11_178
theorem test101_11_182 : allLt 4 (fun i => test101 11 (182 + i)) = true := by
  decide +kernel
theorem upto101_11_186 : allLt 186 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_182 test101_11_182
theorem test101_11_186 : allLt 5 (fun i => test101 11 (186 + i)) = true := by
  decide +kernel
theorem upto101_11_191 : allLt 191 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_186 test101_11_186
theorem test101_11_191 : allLt 7 (fun i => test101 11 (191 + i)) = true := by
  decide +kernel
theorem upto101_11_198 : allLt 198 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_191 test101_11_191
theorem test101_11_198 : allLt 5 (fun i => test101 11 (198 + i)) = true := by
  decide +kernel
theorem upto101_11_203 : allLt 203 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_198 test101_11_198
theorem test101_11_203 : allLt 7 (fun i => test101 11 (203 + i)) = true := by
  decide +kernel
theorem upto101_11_210 : allLt 210 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_203 test101_11_203
theorem test101_11_210 : allLt 5 (fun i => test101 11 (210 + i)) = true := by
  decide +kernel
theorem upto101_11_215 : allLt 215 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_210 test101_11_210
theorem test101_11_215 : allLt 7 (fun i => test101 11 (215 + i)) = true := by
  decide +kernel
theorem upto101_11_222 : allLt 222 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_215 test101_11_215
theorem test101_11_222 : allLt 5 (fun i => test101 11 (222 + i)) = true := by
  decide +kernel
theorem upto101_11_227 : allLt 227 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_222 test101_11_222
theorem test101_11_227 : allLt 7 (fun i => test101 11 (227 + i)) = true := by
  decide +kernel
theorem upto101_11_234 : allLt 234 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_227 test101_11_227
theorem test101_11_234 : allLt 8 (fun i => test101 11 (234 + i)) = true := by
  decide +kernel
theorem upto101_11_242 : allLt 242 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_234 test101_11_234
theorem test101_11_242 : allLt 6 (fun i => test101 11 (242 + i)) = true := by
  decide +kernel
theorem upto101_11_248 : allLt 248 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_242 test101_11_242
theorem test101_11_248 : allLt 5 (fun i => test101 11 (248 + i)) = true := by
  decide +kernel
theorem upto101_11_253 : allLt 253 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_248 test101_11_248
theorem test101_11_253 : allLt 5 (fun i => test101 11 (253 + i)) = true := by
  decide +kernel
theorem upto101_11_258 : allLt 258 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_253 test101_11_253
theorem test101_11_258 : allLt 5 (fun i => test101 11 (258 + i)) = true := by
  decide +kernel
theorem upto101_11_263 : allLt 263 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_258 test101_11_258
theorem test101_11_263 : allLt 11 (fun i => test101 11 (263 + i)) = true := by
  decide +kernel
theorem upto101_11_274 : allLt 274 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_263 test101_11_263
theorem test101_11_274 : allLt 10 (fun i => test101 11 (274 + i)) = true := by
  decide +kernel
theorem upto101_11_284 : allLt 284 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_274 test101_11_274
theorem test101_11_284 : allLt 10 (fun i => test101 11 (284 + i)) = true := by
  decide +kernel
theorem upto101_11_294 : allLt 294 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_284 test101_11_284
theorem test101_11_294 : allLt 10 (fun i => test101 11 (294 + i)) = true := by
  decide +kernel
theorem upto101_11_304 : allLt 304 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_294 test101_11_294
theorem test101_11_304 : allLt 10 (fun i => test101 11 (304 + i)) = true := by
  decide +kernel
theorem upto101_11_314 : allLt 314 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_304 test101_11_304
theorem test101_11_314 : allLt 10 (fun i => test101 11 (314 + i)) = true := by
  decide +kernel
theorem upto101_11_324 : allLt 324 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_314 test101_11_314
theorem test101_11_324 : allLt 10 (fun i => test101 11 (324 + i)) = true := by
  decide +kernel
theorem upto101_11_334 : allLt 334 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_324 test101_11_324
theorem test101_11_334 : allLt 10 (fun i => test101 11 (334 + i)) = true := by
  decide +kernel
theorem upto101_11_344 : allLt 344 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_334 test101_11_334
theorem test101_11_344 : allLt 10 (fun i => test101 11 (344 + i)) = true := by
  decide +kernel
theorem upto101_11_354 : allLt 354 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_344 test101_11_344
theorem test101_11_354 : allLt 10 (fun i => test101 11 (354 + i)) = true := by
  decide +kernel
theorem upto101_11_364 : allLt 364 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_354 test101_11_354
theorem test101_11_364 : allLt 10 (fun i => test101 11 (364 + i)) = true := by
  decide +kernel
theorem upto101_11_374 : allLt 374 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_364 test101_11_364
theorem test101_11_374 : allLt 10 (fun i => test101 11 (374 + i)) = true := by
  decide +kernel
theorem upto101_11_384 : allLt 384 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_374 test101_11_374
theorem test101_11_384 : allLt 10 (fun i => test101 11 (384 + i)) = true := by
  decide +kernel
theorem upto101_11_394 : allLt 394 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_384 test101_11_384
theorem test101_11_394 : allLt 10 (fun i => test101 11 (394 + i)) = true := by
  decide +kernel
theorem upto101_11_404 : allLt 404 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_394 test101_11_394
theorem test101_11_404 : allLt 10 (fun i => test101 11 (404 + i)) = true := by
  decide +kernel
theorem upto101_11_414 : allLt 414 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_404 test101_11_404
theorem test101_11_414 : allLt 10 (fun i => test101 11 (414 + i)) = true := by
  decide +kernel
theorem upto101_11_424 : allLt 424 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_414 test101_11_414
theorem test101_11_424 : allLt 10 (fun i => test101 11 (424 + i)) = true := by
  decide +kernel
theorem upto101_11_434 : allLt 434 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_424 test101_11_424
theorem test101_11_434 : allLt 10 (fun i => test101 11 (434 + i)) = true := by
  decide +kernel
theorem upto101_11_444 : allLt 444 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_434 test101_11_434
theorem test101_11_444 : allLt 10 (fun i => test101 11 (444 + i)) = true := by
  decide +kernel
theorem upto101_11_454 : allLt 454 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_444 test101_11_444
theorem test101_11_454 : allLt 10 (fun i => test101 11 (454 + i)) = true := by
  decide +kernel
theorem upto101_11_464 : allLt 464 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_454 test101_11_454
theorem test101_11_464 : allLt 10 (fun i => test101 11 (464 + i)) = true := by
  decide +kernel
theorem upto101_11_474 : allLt 474 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_464 test101_11_464
theorem test101_11_474 : allLt 10 (fun i => test101 11 (474 + i)) = true := by
  decide +kernel
theorem upto101_11_484 : allLt 484 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_474 test101_11_474
theorem test101_11_484 : allLt 10 (fun i => test101 11 (484 + i)) = true := by
  decide +kernel
theorem upto101_11_494 : allLt 494 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_484 test101_11_484
theorem test101_11_494 : allLt 10 (fun i => test101 11 (494 + i)) = true := by
  decide +kernel
theorem upto101_11_504 : allLt 504 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_494 test101_11_494
theorem test101_11_504 : allLt 10 (fun i => test101 11 (504 + i)) = true := by
  decide +kernel
theorem upto101_11_514 : allLt 514 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_504 test101_11_504
theorem test101_11_514 : allLt 10 (fun i => test101 11 (514 + i)) = true := by
  decide +kernel
theorem upto101_11_524 : allLt 524 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_514 test101_11_514
theorem test101_11_524 : allLt 10 (fun i => test101 11 (524 + i)) = true := by
  decide +kernel
theorem upto101_11_534 : allLt 534 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_524 test101_11_524
theorem test101_11_534 : allLt 10 (fun i => test101 11 (534 + i)) = true := by
  decide +kernel
theorem upto101_11_544 : allLt 544 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_534 test101_11_534
theorem test101_11_544 : allLt 10 (fun i => test101 11 (544 + i)) = true := by
  decide +kernel
theorem upto101_11_554 : allLt 554 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_544 test101_11_544
theorem test101_11_554 : allLt 10 (fun i => test101 11 (554 + i)) = true := by
  decide +kernel
theorem upto101_11_564 : allLt 564 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_554 test101_11_554
theorem test101_11_564 : allLt 10 (fun i => test101 11 (564 + i)) = true := by
  decide +kernel
theorem upto101_11_574 : allLt 574 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_564 test101_11_564
theorem test101_11_574 : allLt 10 (fun i => test101 11 (574 + i)) = true := by
  decide +kernel
theorem upto101_11_584 : allLt 584 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_574 test101_11_574
theorem test101_11_584 : allLt 10 (fun i => test101 11 (584 + i)) = true := by
  decide +kernel
theorem upto101_11_594 : allLt 594 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_584 test101_11_584
theorem test101_11_594 : allLt 10 (fun i => test101 11 (594 + i)) = true := by
  decide +kernel
theorem upto101_11_604 : allLt 604 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_594 test101_11_594
theorem test101_11_604 : allLt 10 (fun i => test101 11 (604 + i)) = true := by
  decide +kernel
theorem upto101_11_614 : allLt 614 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_604 test101_11_604
theorem test101_11_614 : allLt 10 (fun i => test101 11 (614 + i)) = true := by
  decide +kernel
theorem upto101_11_624 : allLt 624 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_614 test101_11_614
theorem test101_11_624 : allLt 10 (fun i => test101 11 (624 + i)) = true := by
  decide +kernel
theorem upto101_11_634 : allLt 634 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_624 test101_11_624
theorem test101_11_634 : allLt 10 (fun i => test101 11 (634 + i)) = true := by
  decide +kernel
theorem upto101_11_644 : allLt 644 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_634 test101_11_634
theorem test101_11_644 : allLt 10 (fun i => test101 11 (644 + i)) = true := by
  decide +kernel
theorem upto101_11_654 : allLt 654 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_644 test101_11_644
theorem test101_11_654 : allLt 10 (fun i => test101 11 (654 + i)) = true := by
  decide +kernel
theorem upto101_11_664 : allLt 664 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_654 test101_11_654
theorem test101_11_664 : allLt 10 (fun i => test101 11 (664 + i)) = true := by
  decide +kernel
theorem upto101_11_674 : allLt 674 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_664 test101_11_664
theorem test101_11_674 : allLt 10 (fun i => test101 11 (674 + i)) = true := by
  decide +kernel
theorem upto101_11_684 : allLt 684 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_674 test101_11_674
theorem test101_11_684 : allLt 2 (fun i => test101 11 (684 + i)) = true := by
  decide +kernel
theorem upto101_11_686 : allLt 686 (test101 11) = true :=
  allLt_glue _ rfl upto101_11_684 test101_11_684

theorem test101_11 : allLt (685 + 1) (test101 11) = true := upto101_11_686

theorem not_homomesic101_len_11 {m : ℕ} (pat : Equiv.Perm (Fin 11)) (adj : Fin (11 - 1) → Bool)
    (hb : ∀ i : Fin (11 - 1), i.1 + 3 < 11 → adj i = true)
    (hx : adj ⟨11 - 3, by omega⟩ = false) (hy : adj ⟨11 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (11 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 9) (by omega) (by decide) cap101_11 (by decide +kernel)
    (fun h => allLt_apply test101_11 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
