import Proofs.LehmerEdge_Length

/-!
Length 18: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases18 : List (ℕ × ℕ × Bool) :=
  []

theorem cases18_ok : ∀ x ∈ cases18, edgeOK 18 x.1 x.2.2 x.2.1 = true :=
  fun _ h => absurd h List.not_mem_nil

theorem killed0_18 : ∀ B < 18, killed 18 0 (B + 1) = true := by decide +kernel

theorem quadOK3_18_2 : quadOK3 cases18 18 2 = true := by decide +kernel
theorem quadOK3_18_3 : quadOK3 cases18 18 3 = true := by decide +kernel
theorem quadOK3_18_4 : quadOK3 cases18 18 4 = true := by decide +kernel
theorem quadOK3_18_5 : quadOK3 cases18 18 5 = true := by decide +kernel
theorem quadOK3_18_6 : quadOK3 cases18 18 6 = true := by decide +kernel
theorem quadOK3_18_7 : quadOK3 cases18 18 7 = true := by decide +kernel
theorem quadOK3_18_8 : quadOK3 cases18 18 8 = true := by decide +kernel
theorem quadOK3_18_9 : quadOK3 cases18 18 9 = true := by decide +kernel
theorem quadOK3_18_10 : quadOK3 cases18 18 10 = true := by decide +kernel
theorem quadOK3_18_11 : quadOK3 cases18 18 11 = true := by decide +kernel
theorem quadOK3_18_12 : quadOK3 cases18 18 12 = true := by decide +kernel
theorem quadOK3_18_13 : quadOK3 cases18 18 13 = true := by decide +kernel
theorem quadOK3_18_14 : quadOK3 cases18 18 14 = true := by decide +kernel
theorem quadOK3_18_15 : quadOK3 cases18 18 15 = true := by decide +kernel
theorem quadOK3_18_16 : quadOK3 cases18 18 16 = true := by decide +kernel
theorem linOK3_18_1 : linOK3 cases18 18 1 = true := by decide +kernel
theorem linOK3_18_2 : linOK3 cases18 18 2 = true := by decide +kernel
theorem linOK3_18_3 : linOK3 cases18 18 3 = true := by decide +kernel
theorem linOK3_18_4 : linOK3 cases18 18 4 = true := by decide +kernel
theorem linOK3_18_5 : linOK3 cases18 18 5 = true := by decide +kernel
theorem linOK3_18_6 : linOK3 cases18 18 6 = true := by decide +kernel
theorem linOK3_18_7 : linOK3 cases18 18 7 = true := by decide +kernel
theorem linOK3_18_8 : linOK3 cases18 18 8 = true := by decide +kernel
theorem linOK3_18_9 : linOK3 cases18 18 9 = true := by decide +kernel
theorem linOK3_18_10 : linOK3 cases18 18 10 = true := by decide +kernel
theorem linOK3_18_11 : linOK3 cases18 18 11 = true := by decide +kernel
theorem linOK3_18_12 : linOK3 cases18 18 12 = true := by decide +kernel
theorem linOK3_18_13 : linOK3 cases18 18 13 = true := by decide +kernel
theorem linOK3_18_14 : linOK3 cases18 18 14 = true := by decide +kernel
theorem linOK3_18_15 : linOK3 cases18 18 15 = true := by decide +kernel
theorem threeOK_18 : threeOK cases18 18 = true := by decide +kernel

theorem not_homomesic_len_18 {m : ℕ} (pat : Equiv.Perm (Fin 18)) (adj : Fin (18 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (18 - 1), i.1 + 3 < 18 → adj i = true) ∧
      adj ⟨18 - 3, by omega⟩ = false ∧ adj ⟨18 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (18 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 16) cases18 (by omega) (by omega) killed0_18 ?_ ?_
    threeOK_18 cases18_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_18_2
    · exact quadOK3_18_3
    · exact quadOK3_18_4
    · exact quadOK3_18_5
    · exact quadOK3_18_6
    · exact quadOK3_18_7
    · exact quadOK3_18_8
    · exact quadOK3_18_9
    · exact quadOK3_18_10
    · exact quadOK3_18_11
    · exact quadOK3_18_12
    · exact quadOK3_18_13
    · exact quadOK3_18_14
    · exact quadOK3_18_15
    · exact quadOK3_18_16
  · intro b h1 h2
    interval_cases b
    · exact linOK3_18_1
    · exact linOK3_18_2
    · exact linOK3_18_3
    · exact linOK3_18_4
    · exact linOK3_18_5
    · exact linOK3_18_6
    · exact linOK3_18_7
    · exact linOK3_18_8
    · exact linOK3_18_9
    · exact linOK3_18_10
    · exact linOK3_18_11
    · exact linOK3_18_12
    · exact linOK3_18_13
    · exact linOK3_18_14
    · exact linOK3_18_15

end LehmerHomomesy
