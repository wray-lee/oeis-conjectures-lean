import Proofs.LehmerEdge_Mask101

/-!
Length 14: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_14 : capOK 14 768 = true := by decide +kernel

theorem upto101_14_127 : allLt 127 (test101 14) = true := by
  decide +kernel
theorem test101_14_127 : allLt 1 (fun i => test101 14 (127 + i)) = true := by
  decide +kernel
theorem upto101_14_128 : allLt 128 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_127 test101_14_127
theorem test101_14_128 : allLt 63 (fun i => test101 14 (128 + i)) = true := by
  decide +kernel
theorem upto101_14_191 : allLt 191 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_128 test101_14_128
theorem test101_14_191 : allLt 1 (fun i => test101 14 (191 + i)) = true := by
  decide +kernel
theorem upto101_14_192 : allLt 192 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_191 test101_14_191
theorem test101_14_192 : allLt 63 (fun i => test101 14 (192 + i)) = true := by
  decide +kernel
theorem upto101_14_255 : allLt 255 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_192 test101_14_192
theorem test101_14_255 : allLt 16 (fun i => test101 14 (255 + i)) = true := by
  decide +kernel
theorem upto101_14_271 : allLt 271 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_255 test101_14_255
theorem test101_14_271 : allLt 16 (fun i => test101 14 (271 + i)) = true := by
  decide +kernel
theorem upto101_14_287 : allLt 287 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_271 test101_14_271
theorem test101_14_287 : allLt 16 (fun i => test101 14 (287 + i)) = true := by
  decide +kernel
theorem upto101_14_303 : allLt 303 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_287 test101_14_287
theorem test101_14_303 : allLt 16 (fun i => test101 14 (303 + i)) = true := by
  decide +kernel
theorem upto101_14_319 : allLt 319 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_303 test101_14_303
theorem test101_14_319 : allLt 16 (fun i => test101 14 (319 + i)) = true := by
  decide +kernel
theorem upto101_14_335 : allLt 335 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_319 test101_14_319
theorem test101_14_335 : allLt 16 (fun i => test101 14 (335 + i)) = true := by
  decide +kernel
theorem upto101_14_351 : allLt 351 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_335 test101_14_335
theorem test101_14_351 : allLt 32 (fun i => test101 14 (351 + i)) = true := by
  decide +kernel
theorem upto101_14_383 : allLt 383 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_351 test101_14_351
theorem test101_14_383 : allLt 48 (fun i => test101 14 (383 + i)) = true := by
  decide +kernel
theorem upto101_14_431 : allLt 431 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_383 test101_14_383
theorem test101_14_431 : allLt 48 (fun i => test101 14 (431 + i)) = true := by
  decide +kernel
theorem upto101_14_479 : allLt 479 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_431 test101_14_431
theorem test101_14_479 : allLt 32 (fun i => test101 14 (479 + i)) = true := by
  decide +kernel
theorem upto101_14_511 : allLt 511 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_479 test101_14_479
theorem test101_14_511 : allLt 24 (fun i => test101 14 (511 + i)) = true := by
  decide +kernel
theorem upto101_14_535 : allLt 535 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_511 test101_14_511
theorem test101_14_535 : allLt 24 (fun i => test101 14 (535 + i)) = true := by
  decide +kernel
theorem upto101_14_559 : allLt 559 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_535 test101_14_535
theorem test101_14_559 : allLt 24 (fun i => test101 14 (559 + i)) = true := by
  decide +kernel
theorem upto101_14_583 : allLt 583 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_559 test101_14_559
theorem test101_14_583 : allLt 24 (fun i => test101 14 (583 + i)) = true := by
  decide +kernel
theorem upto101_14_607 : allLt 607 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_583 test101_14_583
theorem test101_14_607 : allLt 24 (fun i => test101 14 (607 + i)) = true := by
  decide +kernel
theorem upto101_14_631 : allLt 631 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_607 test101_14_607
theorem test101_14_631 : allLt 24 (fun i => test101 14 (631 + i)) = true := by
  decide +kernel
theorem upto101_14_655 : allLt 655 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_631 test101_14_631
theorem test101_14_655 : allLt 24 (fun i => test101 14 (655 + i)) = true := by
  decide +kernel
theorem upto101_14_679 : allLt 679 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_655 test101_14_655
theorem test101_14_679 : allLt 24 (fun i => test101 14 (679 + i)) = true := by
  decide +kernel
theorem upto101_14_703 : allLt 703 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_679 test101_14_679
theorem test101_14_703 : allLt 24 (fun i => test101 14 (703 + i)) = true := by
  decide +kernel
theorem upto101_14_727 : allLt 727 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_703 test101_14_703
theorem test101_14_727 : allLt 24 (fun i => test101 14 (727 + i)) = true := by
  decide +kernel
theorem upto101_14_751 : allLt 751 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_727 test101_14_727
theorem test101_14_751 : allLt 18 (fun i => test101 14 (751 + i)) = true := by
  decide +kernel
theorem upto101_14_769 : allLt 769 (test101 14) = true :=
  allLt_glue _ rfl upto101_14_751 test101_14_751

theorem test101_14 : allLt (768 + 1) (test101 14) = true := upto101_14_769

theorem not_homomesic101_len_14 {m : ℕ} (pat : Equiv.Perm (Fin 14)) (adj : Fin (14 - 1) → Bool)
    (hb : ∀ i : Fin (14 - 1), i.1 + 3 < 14 → adj i = true)
    (hx : adj ⟨14 - 3, by omega⟩ = false) (hy : adj ⟨14 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (14 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 12) (by omega) (by decide) cap101_14 (by decide +kernel)
    (fun h => allLt_apply test101_14 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
