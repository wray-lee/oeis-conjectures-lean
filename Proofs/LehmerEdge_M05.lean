import Proofs.LehmerEdge_Mask101

/-!
Length 5: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_5 : capOK 5 333 = true := by decide +kernel

theorem upto101_5_20 : allLt 20 (test101 5) = true := by
  decide +kernel
theorem test101_5_20 : allLt 22 (fun i => test101 5 (20 + i)) = true := by
  decide +kernel
theorem upto101_5_42 : allLt 42 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_20 test101_5_20
theorem test101_5_42 : allLt 24 (fun i => test101 5 (42 + i)) = true := by
  decide +kernel
theorem upto101_5_66 : allLt 66 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_42 test101_5_42
theorem test101_5_66 : allLt 36 (fun i => test101 5 (66 + i)) = true := by
  decide +kernel
theorem upto101_5_102 : allLt 102 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_66 test101_5_66
theorem test101_5_102 : allLt 38 (fun i => test101 5 (102 + i)) = true := by
  decide +kernel
theorem upto101_5_140 : allLt 140 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_102 test101_5_102
theorem test101_5_140 : allLt 69 (fun i => test101 5 (140 + i)) = true := by
  decide +kernel
theorem upto101_5_209 : allLt 209 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_140 test101_5_140
theorem test101_5_209 : allLt 69 (fun i => test101 5 (209 + i)) = true := by
  decide +kernel
theorem upto101_5_278 : allLt 278 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_209 test101_5_209
theorem test101_5_278 : allLt 56 (fun i => test101 5 (278 + i)) = true := by
  decide +kernel
theorem upto101_5_334 : allLt 334 (test101 5) = true :=
  allLt_glue _ rfl upto101_5_278 test101_5_278

theorem test101_5 : allLt (333 + 1) (test101 5) = true := upto101_5_334

theorem not_homomesic101_len_5 {m : ℕ} (pat : Equiv.Perm (Fin 5)) (adj : Fin (5 - 1) → Bool)
    (hb : ∀ i : Fin (5 - 1), i.1 + 3 < 5 → adj i = true)
    (hx : adj ⟨5 - 3, by omega⟩ = false) (hy : adj ⟨5 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (5 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 3) (by omega) (by decide) cap101_5 (by decide +kernel)
    (fun h => allLt_apply test101_5 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
