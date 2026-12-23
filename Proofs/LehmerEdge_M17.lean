import Proofs.LehmerEdge_Mask101

/-!
Length 17: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_17 : capOK 17 1694 = true := by decide +kernel

theorem upto101_17_254 : allLt 254 (test101 17) = true := by
  decide +kernel
theorem test101_17_254 : allLt 1 (fun i => test101 17 (254 + i)) = true := by
  decide +kernel
theorem upto101_17_255 : allLt 255 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_254 test101_17_254
theorem test101_17_255 : allLt 639 (fun i => test101 17 (255 + i)) = true := by
  decide +kernel
theorem upto101_17_894 : allLt 894 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_255 test101_17_255
theorem test101_17_894 : allLt 192 (fun i => test101 17 (894 + i)) = true := by
  decide +kernel
theorem upto101_17_1086 : allLt 1086 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_894 test101_17_894
theorem test101_17_1086 : allLt 128 (fun i => test101 17 (1086 + i)) = true := by
  decide +kernel
theorem upto101_17_1214 : allLt 1214 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_1086 test101_17_1086
theorem test101_17_1214 : allLt 128 (fun i => test101 17 (1214 + i)) = true := by
  decide +kernel
theorem upto101_17_1342 : allLt 1342 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_1214 test101_17_1214
theorem test101_17_1342 : allLt 128 (fun i => test101 17 (1342 + i)) = true := by
  decide +kernel
theorem upto101_17_1470 : allLt 1470 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_1342 test101_17_1342
theorem test101_17_1470 : allLt 128 (fun i => test101 17 (1470 + i)) = true := by
  decide +kernel
theorem upto101_17_1598 : allLt 1598 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_1470 test101_17_1470
theorem test101_17_1598 : allLt 97 (fun i => test101 17 (1598 + i)) = true := by
  decide +kernel
theorem upto101_17_1695 : allLt 1695 (test101 17) = true :=
  allLt_glue _ rfl upto101_17_1598 test101_17_1598

theorem test101_17 : allLt (1694 + 1) (test101 17) = true := upto101_17_1695

theorem not_homomesic101_len_17 {m : ℕ} (pat : Equiv.Perm (Fin 17)) (adj : Fin (17 - 1) → Bool)
    (hb : ∀ i : Fin (17 - 1), i.1 + 3 < 17 → adj i = true)
    (hx : adj ⟨17 - 3, by omega⟩ = false) (hy : adj ⟨17 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (17 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 15) (by omega) (by decide) cap101_17 (by decide +kernel)
    (fun h => allLt_apply test101_17 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
