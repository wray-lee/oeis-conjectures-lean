import Proofs.LehmerEdge_Mask101

/-!
Length 15: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_15 : capOK 15 426 = true := by decide +kernel

theorem upto101_15_254 : allLt 254 (test101 15) = true := by
  decide +kernel
theorem test101_15_254 : allLt 32 (fun i => test101 15 (254 + i)) = true := by
  decide +kernel
theorem upto101_15_286 : allLt 286 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_254 test101_15_254
theorem test101_15_286 : allLt 16 (fun i => test101 15 (286 + i)) = true := by
  decide +kernel
theorem upto101_15_302 : allLt 302 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_286 test101_15_286
theorem test101_15_302 : allLt 32 (fun i => test101 15 (302 + i)) = true := by
  decide +kernel
theorem upto101_15_334 : allLt 334 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_302 test101_15_302
theorem test101_15_334 : allLt 16 (fun i => test101 15 (334 + i)) = true := by
  decide +kernel
theorem upto101_15_350 : allLt 350 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_334 test101_15_334
theorem test101_15_350 : allLt 32 (fun i => test101 15 (350 + i)) = true := by
  decide +kernel
theorem upto101_15_382 : allLt 382 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_350 test101_15_350
theorem test101_15_382 : allLt 16 (fun i => test101 15 (382 + i)) = true := by
  decide +kernel
theorem upto101_15_398 : allLt 398 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_382 test101_15_382
theorem test101_15_398 : allLt 29 (fun i => test101 15 (398 + i)) = true := by
  decide +kernel
theorem upto101_15_427 : allLt 427 (test101 15) = true :=
  allLt_glue _ rfl upto101_15_398 test101_15_398

theorem test101_15 : allLt (426 + 1) (test101 15) = true := upto101_15_427

theorem not_homomesic101_len_15 {m : ℕ} (pat : Equiv.Perm (Fin 15)) (adj : Fin (15 - 1) → Bool)
    (hb : ∀ i : Fin (15 - 1), i.1 + 3 < 15 → adj i = true)
    (hx : adj ⟨15 - 3, by omega⟩ = false) (hy : adj ⟨15 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (15 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 13) (by omega) (by decide) cap101_15 (by decide +kernel)
    (fun h => allLt_apply test101_15 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
