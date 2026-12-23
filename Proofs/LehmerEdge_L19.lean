import Proofs.LehmerEdge_Length

/-!
Length 19: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases19_0 : List (ℕ × ℕ × Bool) := [
  (637, 14, true)]

theorem cases19_0_ok : ∀ x ∈ cases19_0, edgeOK 19 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases19 : List (ℕ × ℕ × Bool) :=
  cases19_0

theorem cases19_ok : ∀ x ∈ cases19, edgeOK 19 x.1 x.2.2 x.2.1 = true :=
  cases19_0_ok

theorem killed0_19 : ∀ B < 19, killed 19 0 (B + 1) = true := by decide +kernel

theorem quadOK3_19_2 : quadOK3 cases19 19 2 = true := by decide +kernel
theorem quadOK3_19_3 : quadOK3 cases19 19 3 = true := by decide +kernel
theorem quadOK3_19_4 : quadOK3 cases19 19 4 = true := by decide +kernel
theorem quadOK3_19_5 : quadOK3 cases19 19 5 = true := by decide +kernel
theorem quadOK3_19_6 : quadOK3 cases19 19 6 = true := by decide +kernel
theorem quadOK3_19_7 : quadOK3 cases19 19 7 = true := by decide +kernel
theorem quadOK3_19_8 : quadOK3 cases19 19 8 = true := by decide +kernel
theorem quadOK3_19_9 : quadOK3 cases19 19 9 = true := by decide +kernel
theorem quadOK3_19_10 : quadOK3 cases19 19 10 = true := by decide +kernel
theorem quadOK3_19_11 : quadOK3 cases19 19 11 = true := by decide +kernel
theorem quadOK3_19_12 : quadOK3 cases19 19 12 = true := by decide +kernel
theorem quadOK3_19_13 : quadOK3 cases19 19 13 = true := by decide +kernel
theorem quadOK3_19_14 : quadOK3 cases19 19 14 = true := by decide +kernel
theorem quadOK3_19_15 : quadOK3 cases19 19 15 = true := by decide +kernel
theorem quadOK3_19_16 : quadOK3 cases19 19 16 = true := by decide +kernel
theorem quadOK3_19_17 : quadOK3 cases19 19 17 = true := by decide +kernel
theorem linOK3_19_1 : linOK3 cases19 19 1 = true := by decide +kernel
theorem linOK3_19_2 : linOK3 cases19 19 2 = true := by decide +kernel
theorem linOK3_19_3 : linOK3 cases19 19 3 = true := by decide +kernel
theorem linOK3_19_4 : linOK3 cases19 19 4 = true := by decide +kernel
theorem linOK3_19_5 : linOK3 cases19 19 5 = true := by decide +kernel
theorem linOK3_19_6 : linOK3 cases19 19 6 = true := by decide +kernel
theorem linOK3_19_7 : linOK3 cases19 19 7 = true := by decide +kernel
theorem linOK3_19_8 : linOK3 cases19 19 8 = true := by decide +kernel
theorem linOK3_19_9 : linOK3 cases19 19 9 = true := by decide +kernel
theorem linOK3_19_10 : linOK3 cases19 19 10 = true := by decide +kernel
theorem linOK3_19_11 : linOK3 cases19 19 11 = true := by decide +kernel
theorem linOK3_19_12 : linOK3 cases19 19 12 = true := by decide +kernel
theorem linOK3_19_13 : linOK3 cases19 19 13 = true := by decide +kernel
theorem linOK3_19_14 : linOK3 cases19 19 14 = true := by decide +kernel
theorem linOK3_19_15 : linOK3 cases19 19 15 = true := by decide +kernel
theorem linOK3_19_16 : linOK3 cases19 19 16 = true := by decide +kernel
theorem threeOK_19 : threeOK cases19 19 = true := by decide +kernel

theorem not_homomesic_len_19 {m : ℕ} (pat : Equiv.Perm (Fin 19)) (adj : Fin (19 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (19 - 1), i.1 + 3 < 19 → adj i = true) ∧
      adj ⟨19 - 3, by omega⟩ = false ∧ adj ⟨19 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (19 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 17) cases19 (by omega) (by omega) killed0_19 ?_ ?_
    threeOK_19 cases19_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_19_2
    · exact quadOK3_19_3
    · exact quadOK3_19_4
    · exact quadOK3_19_5
    · exact quadOK3_19_6
    · exact quadOK3_19_7
    · exact quadOK3_19_8
    · exact quadOK3_19_9
    · exact quadOK3_19_10
    · exact quadOK3_19_11
    · exact quadOK3_19_12
    · exact quadOK3_19_13
    · exact quadOK3_19_14
    · exact quadOK3_19_15
    · exact quadOK3_19_16
    · exact quadOK3_19_17
  · intro b h1 h2
    interval_cases b
    · exact linOK3_19_1
    · exact linOK3_19_2
    · exact linOK3_19_3
    · exact linOK3_19_4
    · exact linOK3_19_5
    · exact linOK3_19_6
    · exact linOK3_19_7
    · exact linOK3_19_8
    · exact linOK3_19_9
    · exact linOK3_19_10
    · exact linOK3_19_11
    · exact linOK3_19_12
    · exact linOK3_19_13
    · exact linOK3_19_14
    · exact linOK3_19_15
    · exact linOK3_19_16

end LehmerHomomesy
