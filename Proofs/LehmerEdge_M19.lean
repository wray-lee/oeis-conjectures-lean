import Proofs.LehmerEdge_Mask101

/-!
Length 19: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_19 : capOK 19 631 = true := by decide +kernel

theorem upto101_19_632 : allLt 632 (test101 19) = true := by
  decide +kernel

theorem test101_19 : allLt (631 + 1) (test101 19) = true := upto101_19_632

theorem not_homomesic101_len_19 {m : ℕ} (pat : Equiv.Perm (Fin 19)) (adj : Fin (19 - 1) → Bool)
    (hb : ∀ i : Fin (19 - 1), i.1 + 3 < 19 → adj i = true)
    (hx : adj ⟨19 - 3, by omega⟩ = false) (hy : adj ⟨19 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (19 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 17) (by omega) (by decide) cap101_19 (by decide +kernel)
    (fun h => allLt_apply test101_19 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
