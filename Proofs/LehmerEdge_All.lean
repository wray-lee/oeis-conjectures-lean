import Proofs.LehmerChar_T1
import Proofs.LehmerEdge_L05
import Proofs.LehmerEdge_M05
import Proofs.LehmerEdge_L06
import Proofs.LehmerEdge_M06
import Proofs.LehmerEdge_L07
import Proofs.LehmerEdge_M07
import Proofs.LehmerEdge_L08
import Proofs.LehmerEdge_M08
import Proofs.LehmerEdge_L09
import Proofs.LehmerEdge_M09
import Proofs.LehmerEdge_L10
import Proofs.LehmerEdge_M10
import Proofs.LehmerEdge_L11
import Proofs.LehmerEdge_M11
import Proofs.LehmerEdge_L12
import Proofs.LehmerEdge_M12
import Proofs.LehmerEdge_L13
import Proofs.LehmerEdge_M13
import Proofs.LehmerEdge_L14
import Proofs.LehmerEdge_M14
import Proofs.LehmerEdge_L15
import Proofs.LehmerEdge_M15
import Proofs.LehmerEdge_L16
import Proofs.LehmerEdge_M16
import Proofs.LehmerEdge_L17
import Proofs.LehmerEdge_M17
import Proofs.LehmerEdge_L18
import Proofs.LehmerEdge_M18
import Proofs.LehmerEdge_L19
import Proofs.LehmerEdge_M19

/-!
No single vincular pattern of length at least four is homomesic under
Lehmer code rotation.
-/

namespace LehmerHomomesy

/-- Lengths five to nineteen. -/
theorem vincular_single_not_homomesic_mid {k m : ℕ} (hk : 5 ≤ k) (hk2 : k < 20)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (k + m)) => (occGen pat adj σ : ℤ)) := by
  by_cases h : (∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true
  · obtain ⟨hb, hx, hy⟩ := h
    interval_cases k
    · exact not_homomesic101_len_5 pat adj hb hx hy
    · exact not_homomesic101_len_6 pat adj hb hx hy
    · exact not_homomesic101_len_7 pat adj hb hx hy
    · exact not_homomesic101_len_8 pat adj hb hx hy
    · exact not_homomesic101_len_9 pat adj hb hx hy
    · exact not_homomesic101_len_10 pat adj hb hx hy
    · exact not_homomesic101_len_11 pat adj hb hx hy
    · exact not_homomesic101_len_12 pat adj hb hx hy
    · exact not_homomesic101_len_13 pat adj hb hx hy
    · exact not_homomesic101_len_14 pat adj hb hx hy
    · exact not_homomesic101_len_15 pat adj hb hx hy
    · exact not_homomesic101_len_16 pat adj hb hx hy
    · exact not_homomesic101_len_17 pat adj hb hx hy
    · exact not_homomesic101_len_18 pat adj hb hx hy
    · exact not_homomesic101_len_19 pat adj hb hx hy
  · interval_cases k
    · exact not_homomesic_len_5 pat adj h
    · exact not_homomesic_len_6 pat adj h
    · exact not_homomesic_len_7 pat adj h
    · exact not_homomesic_len_8 pat adj h
    · exact not_homomesic_len_9 pat adj h
    · exact not_homomesic_len_10 pat adj h
    · exact not_homomesic_len_11 pat adj h
    · exact not_homomesic_len_12 pat adj h
    · exact not_homomesic_len_13 pat adj h
    · exact not_homomesic_len_14 pat adj h
    · exact not_homomesic_len_15 pat adj h
    · exact not_homomesic_len_16 pat adj h
    · exact not_homomesic_len_17 pat adj h
    · exact not_homomesic_len_18 pat adj h
    · exact not_homomesic_len_19 pat adj h

/-- No single vincular pattern of length `k ≥ 4`, with any adjacency mask, is
homomesic under Lehmer code rotation on `S_n`, for any `n ≥ k`. -/
theorem vincular_single_not_homomesic {k n : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  rcases Nat.lt_or_ge k 20 with h20 | h20
  · rcases Nat.lt_or_ge k 5 with h5 | h5
    · obtain rfl : k = 4 := by omega
      exact vincular4_single_not_homomesic hn pat adj
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact vincular_single_not_homomesic_mid h5 h20 pat adj
  · exact vincular_single_not_homomesic_all h20 hn pat adj

end LehmerHomomesy
