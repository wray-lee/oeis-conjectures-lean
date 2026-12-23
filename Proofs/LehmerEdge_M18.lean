import Proofs.LehmerEdge_Mask101

/-!
Length 18: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_18 : capOK 18 1069 = true := by decide +kernel

theorem upto101_18_1070 : allLt 1070 (test101 18) = true := by
  decide +kernel

theorem test101_18 : allLt (1069 + 1) (test101 18) = true := upto101_18_1070

theorem not_homomesic101_len_18 {m : ℕ} (pat : Equiv.Perm (Fin 18)) (adj : Fin (18 - 1) → Bool)
    (hb : ∀ i : Fin (18 - 1), i.1 + 3 < 18 → adj i = true)
    (hx : adj ⟨18 - 3, by omega⟩ = false) (hy : adj ⟨18 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (18 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 16) (by omega) (by decide) cap101_18 (by decide +kernel)
    (fun h => allLt_apply test101_18 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
