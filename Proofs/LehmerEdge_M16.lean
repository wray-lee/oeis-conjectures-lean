import Proofs.LehmerEdge_Mask101

/-!
Length 16: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_16 : capOK 16 911 = true := by decide +kernel

theorem upto101_16_767 : allLt 767 (test101 16) = true := by
  decide +kernel
theorem test101_16_767 : allLt 128 (fun i => test101 16 (767 + i)) = true := by
  decide +kernel
theorem upto101_16_895 : allLt 895 (test101 16) = true :=
  allLt_glue _ rfl upto101_16_767 test101_16_767
theorem test101_16_895 : allLt 17 (fun i => test101 16 (895 + i)) = true := by
  decide +kernel
theorem upto101_16_912 : allLt 912 (test101 16) = true :=
  allLt_glue _ rfl upto101_16_895 test101_16_895

theorem test101_16 : allLt (911 + 1) (test101 16) = true := upto101_16_912

theorem not_homomesic101_len_16 {m : ℕ} (pat : Equiv.Perm (Fin 16)) (adj : Fin (16 - 1) → Bool)
    (hb : ∀ i : Fin (16 - 1), i.1 + 3 < 16 → adj i = true)
    (hx : adj ⟨16 - 3, by omega⟩ = false) (hy : adj ⟨16 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (16 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 14) (by omega) (by decide) cap101_16 (by decide +kernel)
    (fun h => allLt_apply test101_16 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
