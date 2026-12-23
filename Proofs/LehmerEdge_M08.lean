import Proofs.LehmerEdge_Mask101

/-!
Length 8: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_8 : capOK 8 522 = true := by decide +kernel

theorem upto101_8_31 : allLt 31 (test101 8) = true := by
  decide +kernel
theorem test101_8_31 : allLt 16 (fun i => test101 8 (31 + i)) = true := by
  decide +kernel
theorem upto101_8_47 : allLt 47 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_31 test101_8_31
theorem test101_8_47 : allLt 12 (fun i => test101 8 (47 + i)) = true := by
  decide +kernel
theorem upto101_8_59 : allLt 59 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_47 test101_8_47
theorem test101_8_59 : allLt 8 (fun i => test101 8 (59 + i)) = true := by
  decide +kernel
theorem upto101_8_67 : allLt 67 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_59 test101_8_59
theorem test101_8_67 : allLt 8 (fun i => test101 8 (67 + i)) = true := by
  decide +kernel
theorem upto101_8_75 : allLt 75 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_67 test101_8_67
theorem test101_8_75 : allLt 12 (fun i => test101 8 (75 + i)) = true := by
  decide +kernel
theorem upto101_8_87 : allLt 87 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_75 test101_8_75
theorem test101_8_87 : allLt 12 (fun i => test101 8 (87 + i)) = true := by
  decide +kernel
theorem upto101_8_99 : allLt 99 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_87 test101_8_87
theorem test101_8_99 : allLt 15 (fun i => test101 8 (99 + i)) = true := by
  decide +kernel
theorem upto101_8_114 : allLt 114 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_99 test101_8_99
theorem test101_8_114 : allLt 9 (fun i => test101 8 (114 + i)) = true := by
  decide +kernel
theorem upto101_8_123 : allLt 123 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_114 test101_8_114
theorem test101_8_123 : allLt 7 (fun i => test101 8 (123 + i)) = true := by
  decide +kernel
theorem upto101_8_130 : allLt 130 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_123 test101_8_123
theorem test101_8_130 : allLt 7 (fun i => test101 8 (130 + i)) = true := by
  decide +kernel
theorem upto101_8_137 : allLt 137 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_130 test101_8_130
theorem test101_8_137 : allLt 7 (fun i => test101 8 (137 + i)) = true := by
  decide +kernel
theorem upto101_8_144 : allLt 144 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_137 test101_8_137
theorem test101_8_144 : allLt 7 (fun i => test101 8 (144 + i)) = true := by
  decide +kernel
theorem upto101_8_151 : allLt 151 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_144 test101_8_144
theorem test101_8_151 : allLt 7 (fun i => test101 8 (151 + i)) = true := by
  decide +kernel
theorem upto101_8_158 : allLt 158 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_151 test101_8_151
theorem test101_8_158 : allLt 7 (fun i => test101 8 (158 + i)) = true := by
  decide +kernel
theorem upto101_8_165 : allLt 165 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_158 test101_8_158
theorem test101_8_165 : allLt 7 (fun i => test101 8 (165 + i)) = true := by
  decide +kernel
theorem upto101_8_172 : allLt 172 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_165 test101_8_165
theorem test101_8_172 : allLt 7 (fun i => test101 8 (172 + i)) = true := by
  decide +kernel
theorem upto101_8_179 : allLt 179 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_172 test101_8_172
theorem test101_8_179 : allLt 7 (fun i => test101 8 (179 + i)) = true := by
  decide +kernel
theorem upto101_8_186 : allLt 186 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_179 test101_8_179
theorem test101_8_186 : allLt 7 (fun i => test101 8 (186 + i)) = true := by
  decide +kernel
theorem upto101_8_193 : allLt 193 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_186 test101_8_186
theorem test101_8_193 : allLt 7 (fun i => test101 8 (193 + i)) = true := by
  decide +kernel
theorem upto101_8_200 : allLt 200 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_193 test101_8_193
theorem test101_8_200 : allLt 7 (fun i => test101 8 (200 + i)) = true := by
  decide +kernel
theorem upto101_8_207 : allLt 207 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_200 test101_8_200
theorem test101_8_207 : allLt 7 (fun i => test101 8 (207 + i)) = true := by
  decide +kernel
theorem upto101_8_214 : allLt 214 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_207 test101_8_207
theorem test101_8_214 : allLt 9 (fun i => test101 8 (214 + i)) = true := by
  decide +kernel
theorem upto101_8_223 : allLt 223 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_214 test101_8_214
theorem test101_8_223 : allLt 11 (fun i => test101 8 (223 + i)) = true := by
  decide +kernel
theorem upto101_8_234 : allLt 234 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_223 test101_8_223
theorem test101_8_234 : allLt 11 (fun i => test101 8 (234 + i)) = true := by
  decide +kernel
theorem upto101_8_245 : allLt 245 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_234 test101_8_234
theorem test101_8_245 : allLt 11 (fun i => test101 8 (245 + i)) = true := by
  decide +kernel
theorem upto101_8_256 : allLt 256 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_245 test101_8_245
theorem test101_8_256 : allLt 11 (fun i => test101 8 (256 + i)) = true := by
  decide +kernel
theorem upto101_8_267 : allLt 267 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_256 test101_8_256
theorem test101_8_267 : allLt 11 (fun i => test101 8 (267 + i)) = true := by
  decide +kernel
theorem upto101_8_278 : allLt 278 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_267 test101_8_267
theorem test101_8_278 : allLt 11 (fun i => test101 8 (278 + i)) = true := by
  decide +kernel
theorem upto101_8_289 : allLt 289 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_278 test101_8_278
theorem test101_8_289 : allLt 11 (fun i => test101 8 (289 + i)) = true := by
  decide +kernel
theorem upto101_8_300 : allLt 300 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_289 test101_8_289
theorem test101_8_300 : allLt 11 (fun i => test101 8 (300 + i)) = true := by
  decide +kernel
theorem upto101_8_311 : allLt 311 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_300 test101_8_300
theorem test101_8_311 : allLt 11 (fun i => test101 8 (311 + i)) = true := by
  decide +kernel
theorem upto101_8_322 : allLt 322 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_311 test101_8_311
theorem test101_8_322 : allLt 11 (fun i => test101 8 (322 + i)) = true := by
  decide +kernel
theorem upto101_8_333 : allLt 333 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_322 test101_8_322
theorem test101_8_333 : allLt 11 (fun i => test101 8 (333 + i)) = true := by
  decide +kernel
theorem upto101_8_344 : allLt 344 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_333 test101_8_333
theorem test101_8_344 : allLt 11 (fun i => test101 8 (344 + i)) = true := by
  decide +kernel
theorem upto101_8_355 : allLt 355 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_344 test101_8_344
theorem test101_8_355 : allLt 11 (fun i => test101 8 (355 + i)) = true := by
  decide +kernel
theorem upto101_8_366 : allLt 366 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_355 test101_8_355
theorem test101_8_366 : allLt 11 (fun i => test101 8 (366 + i)) = true := by
  decide +kernel
theorem upto101_8_377 : allLt 377 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_366 test101_8_366
theorem test101_8_377 : allLt 11 (fun i => test101 8 (377 + i)) = true := by
  decide +kernel
theorem upto101_8_388 : allLt 388 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_377 test101_8_377
theorem test101_8_388 : allLt 11 (fun i => test101 8 (388 + i)) = true := by
  decide +kernel
theorem upto101_8_399 : allLt 399 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_388 test101_8_388
theorem test101_8_399 : allLt 11 (fun i => test101 8 (399 + i)) = true := by
  decide +kernel
theorem upto101_8_410 : allLt 410 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_399 test101_8_399
theorem test101_8_410 : allLt 11 (fun i => test101 8 (410 + i)) = true := by
  decide +kernel
theorem upto101_8_421 : allLt 421 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_410 test101_8_410
theorem test101_8_421 : allLt 11 (fun i => test101 8 (421 + i)) = true := by
  decide +kernel
theorem upto101_8_432 : allLt 432 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_421 test101_8_421
theorem test101_8_432 : allLt 19 (fun i => test101 8 (432 + i)) = true := by
  decide +kernel
theorem upto101_8_451 : allLt 451 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_432 test101_8_432
theorem test101_8_451 : allLt 22 (fun i => test101 8 (451 + i)) = true := by
  decide +kernel
theorem upto101_8_473 : allLt 473 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_451 test101_8_451
theorem test101_8_473 : allLt 22 (fun i => test101 8 (473 + i)) = true := by
  decide +kernel
theorem upto101_8_495 : allLt 495 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_473 test101_8_473
theorem test101_8_495 : allLt 22 (fun i => test101 8 (495 + i)) = true := by
  decide +kernel
theorem upto101_8_517 : allLt 517 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_495 test101_8_495
theorem test101_8_517 : allLt 6 (fun i => test101 8 (517 + i)) = true := by
  decide +kernel
theorem upto101_8_523 : allLt 523 (test101 8) = true :=
  allLt_glue _ rfl upto101_8_517 test101_8_517

theorem test101_8 : allLt (522 + 1) (test101 8) = true := upto101_8_523

theorem not_homomesic101_len_8 {m : ℕ} (pat : Equiv.Perm (Fin 8)) (adj : Fin (8 - 1) → Bool)
    (hb : ∀ i : Fin (8 - 1), i.1 + 3 < 8 → adj i = true)
    (hx : adj ⟨8 - 3, by omega⟩ = false) (hy : adj ⟨8 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (8 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 6) (by omega) (by decide) cap101_8 (by decide +kernel)
    (fun h => allLt_apply test101_8 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
