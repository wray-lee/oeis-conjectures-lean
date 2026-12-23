import Proofs.LehmerEdge_Mask101

/-!
Length 13: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_13 : capOK 13 697 = true := by decide +kernel

theorem upto101_13_62 : allLt 62 (test101 13) = true := by
  decide +kernel
theorem test101_13_62 : allLt 1 (fun i => test101 13 (62 + i)) = true := by
  decide +kernel
theorem upto101_13_63 : allLt 63 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_62 test101_13_62
theorem test101_13_63 : allLt 31 (fun i => test101 13 (63 + i)) = true := by
  decide +kernel
theorem upto101_13_94 : allLt 94 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_63 test101_13_63
theorem test101_13_94 : allLt 1 (fun i => test101 13 (94 + i)) = true := by
  decide +kernel
theorem upto101_13_95 : allLt 95 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_94 test101_13_94
theorem test101_13_95 : allLt 47 (fun i => test101 13 (95 + i)) = true := by
  decide +kernel
theorem upto101_13_142 : allLt 142 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_95 test101_13_95
theorem test101_13_142 : allLt 1 (fun i => test101 13 (142 + i)) = true := by
  decide +kernel
theorem upto101_13_143 : allLt 143 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_142 test101_13_142
theorem test101_13_143 : allLt 15 (fun i => test101 13 (143 + i)) = true := by
  decide +kernel
theorem upto101_13_158 : allLt 158 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_143 test101_13_143
theorem test101_13_158 : allLt 1 (fun i => test101 13 (158 + i)) = true := by
  decide +kernel
theorem upto101_13_159 : allLt 159 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_158 test101_13_158
theorem test101_13_159 : allLt 32 (fun i => test101 13 (159 + i)) = true := by
  decide +kernel
theorem upto101_13_191 : allLt 191 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_159 test101_13_159
theorem test101_13_191 : allLt 32 (fun i => test101 13 (191 + i)) = true := by
  decide +kernel
theorem upto101_13_223 : allLt 223 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_191 test101_13_191
theorem test101_13_223 : allLt 23 (fun i => test101 13 (223 + i)) = true := by
  decide +kernel
theorem upto101_13_246 : allLt 246 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_223 test101_13_223
theorem test101_13_246 : allLt 8 (fun i => test101 13 (246 + i)) = true := by
  decide +kernel
theorem upto101_13_254 : allLt 254 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_246 test101_13_246
theorem test101_13_254 : allLt 8 (fun i => test101 13 (254 + i)) = true := by
  decide +kernel
theorem upto101_13_262 : allLt 262 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_254 test101_13_254
theorem test101_13_262 : allLt 8 (fun i => test101 13 (262 + i)) = true := by
  decide +kernel
theorem upto101_13_270 : allLt 270 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_262 test101_13_262
theorem test101_13_270 : allLt 8 (fun i => test101 13 (270 + i)) = true := by
  decide +kernel
theorem upto101_13_278 : allLt 278 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_270 test101_13_270
theorem test101_13_278 : allLt 8 (fun i => test101 13 (278 + i)) = true := by
  decide +kernel
theorem upto101_13_286 : allLt 286 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_278 test101_13_278
theorem test101_13_286 : allLt 8 (fun i => test101 13 (286 + i)) = true := by
  decide +kernel
theorem upto101_13_294 : allLt 294 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_286 test101_13_286
theorem test101_13_294 : allLt 8 (fun i => test101 13 (294 + i)) = true := by
  decide +kernel
theorem upto101_13_302 : allLt 302 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_294 test101_13_294
theorem test101_13_302 : allLt 16 (fun i => test101 13 (302 + i)) = true := by
  decide +kernel
theorem upto101_13_318 : allLt 318 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_302 test101_13_302
theorem test101_13_318 : allLt 25 (fun i => test101 13 (318 + i)) = true := by
  decide +kernel
theorem upto101_13_343 : allLt 343 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_318 test101_13_318
theorem test101_13_343 : allLt 31 (fun i => test101 13 (343 + i)) = true := by
  decide +kernel
theorem upto101_13_374 : allLt 374 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_343 test101_13_343
theorem test101_13_374 : allLt 25 (fun i => test101 13 (374 + i)) = true := by
  decide +kernel
theorem upto101_13_399 : allLt 399 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_374 test101_13_374
theorem test101_13_399 : allLt 31 (fun i => test101 13 (399 + i)) = true := by
  decide +kernel
theorem upto101_13_430 : allLt 430 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_399 test101_13_399
theorem test101_13_430 : allLt 25 (fun i => test101 13 (430 + i)) = true := by
  decide +kernel
theorem upto101_13_455 : allLt 455 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_430 test101_13_430
theorem test101_13_455 : allLt 31 (fun i => test101 13 (455 + i)) = true := by
  decide +kernel
theorem upto101_13_486 : allLt 486 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_455 test101_13_455
theorem test101_13_486 : allLt 20 (fun i => test101 13 (486 + i)) = true := by
  decide +kernel
theorem upto101_13_506 : allLt 506 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_486 test101_13_486
theorem test101_13_506 : allLt 13 (fun i => test101 13 (506 + i)) = true := by
  decide +kernel
theorem upto101_13_519 : allLt 519 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_506 test101_13_506
theorem test101_13_519 : allLt 15 (fun i => test101 13 (519 + i)) = true := by
  decide +kernel
theorem upto101_13_534 : allLt 534 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_519 test101_13_519
theorem test101_13_534 : allLt 13 (fun i => test101 13 (534 + i)) = true := by
  decide +kernel
theorem upto101_13_547 : allLt 547 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_534 test101_13_534
theorem test101_13_547 : allLt 15 (fun i => test101 13 (547 + i)) = true := by
  decide +kernel
theorem upto101_13_562 : allLt 562 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_547 test101_13_547
theorem test101_13_562 : allLt 13 (fun i => test101 13 (562 + i)) = true := by
  decide +kernel
theorem upto101_13_575 : allLt 575 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_562 test101_13_562
theorem test101_13_575 : allLt 15 (fun i => test101 13 (575 + i)) = true := by
  decide +kernel
theorem upto101_13_590 : allLt 590 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_575 test101_13_575
theorem test101_13_590 : allLt 13 (fun i => test101 13 (590 + i)) = true := by
  decide +kernel
theorem upto101_13_603 : allLt 603 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_590 test101_13_590
theorem test101_13_603 : allLt 15 (fun i => test101 13 (603 + i)) = true := by
  decide +kernel
theorem upto101_13_618 : allLt 618 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_603 test101_13_603
theorem test101_13_618 : allLt 13 (fun i => test101 13 (618 + i)) = true := by
  decide +kernel
theorem upto101_13_631 : allLt 631 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_618 test101_13_618
theorem test101_13_631 : allLt 15 (fun i => test101 13 (631 + i)) = true := by
  decide +kernel
theorem upto101_13_646 : allLt 646 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_631 test101_13_631
theorem test101_13_646 : allLt 13 (fun i => test101 13 (646 + i)) = true := by
  decide +kernel
theorem upto101_13_659 : allLt 659 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_646 test101_13_646
theorem test101_13_659 : allLt 15 (fun i => test101 13 (659 + i)) = true := by
  decide +kernel
theorem upto101_13_674 : allLt 674 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_659 test101_13_659
theorem test101_13_674 : allLt 13 (fun i => test101 13 (674 + i)) = true := by
  decide +kernel
theorem upto101_13_687 : allLt 687 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_674 test101_13_674
theorem test101_13_687 : allLt 11 (fun i => test101 13 (687 + i)) = true := by
  decide +kernel
theorem upto101_13_698 : allLt 698 (test101 13) = true :=
  allLt_glue _ rfl upto101_13_687 test101_13_687

theorem test101_13 : allLt (697 + 1) (test101 13) = true := upto101_13_698

theorem not_homomesic101_len_13 {m : ℕ} (pat : Equiv.Perm (Fin 13)) (adj : Fin (13 - 1) → Bool)
    (hb : ∀ i : Fin (13 - 1), i.1 + 3 < 13 → adj i = true)
    (hx : adj ⟨13 - 3, by omega⟩ = false) (hy : adj ⟨13 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (13 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 11) (by omega) (by decide) cap101_13 (by decide +kernel)
    (fun h => allLt_apply test101_13 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
