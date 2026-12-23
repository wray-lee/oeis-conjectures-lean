import Proofs.LehmerEdge_Length

/-!
Length 17: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases17_0 : List (ℕ × ℕ × Bool) := [
  (247, 14, true), (510, 1, false), (511, 1, false), (573, 1, false), (575, 1, false), (637, 1,
  false)]

theorem cases17_0_ok : ∀ x ∈ cases17_0, edgeOK 17 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases17_1 : List (ℕ × ℕ × Bool) := [
  (638, 1, false)]

theorem cases17_1_ok : ∀ x ∈ cases17_1, edgeOK 17 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases17 : List (ℕ × ℕ × Bool) :=
  cases17_0 ++
  (cases17_1)

theorem cases17_ok : ∀ x ∈ cases17, edgeOK 17 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases17_0_ok,
  cases17_1_ok⟩

theorem killed0_17 : ∀ B < 17, killed 17 0 (B + 1) = true := by decide +kernel

theorem quadOK3_17_2 : quadOK3 cases17 17 2 = true := by decide +kernel
theorem quadOK3_17_3 : quadOK3 cases17 17 3 = true := by decide +kernel
theorem quadOK3_17_4 : quadOK3 cases17 17 4 = true := by decide +kernel
theorem quadOK3_17_5 : quadOK3 cases17 17 5 = true := by decide +kernel
theorem quadOK3_17_6 : quadOK3 cases17 17 6 = true := by decide +kernel
theorem quadOK3_17_7 : quadOK3 cases17 17 7 = true := by decide +kernel
theorem quadOK3_17_8 : quadOK3 cases17 17 8 = true := by decide +kernel
theorem quadOK3_17_9 : quadOK3 cases17 17 9 = true := by decide +kernel
theorem quadOK3_17_10 : quadOK3 cases17 17 10 = true := by decide +kernel
theorem quadOK3_17_11 : quadOK3 cases17 17 11 = true := by decide +kernel
theorem quadOK3_17_12 : quadOK3 cases17 17 12 = true := by decide +kernel
theorem quadOK3_17_13 : quadOK3 cases17 17 13 = true := by decide +kernel
theorem quadOK3_17_14 : quadOK3 cases17 17 14 = true := by decide +kernel
theorem quadOK3_17_15 : quadOK3 cases17 17 15 = true := by decide +kernel
theorem linOK3_17_1 : linOK3 cases17 17 1 = true := by decide +kernel
theorem linOK3_17_2 : linOK3 cases17 17 2 = true := by decide +kernel
theorem linOK3_17_3 : linOK3 cases17 17 3 = true := by decide +kernel
theorem linOK3_17_4 : linOK3 cases17 17 4 = true := by decide +kernel
theorem linOK3_17_5 : linOK3 cases17 17 5 = true := by decide +kernel
theorem linOK3_17_6 : linOK3 cases17 17 6 = true := by decide +kernel
theorem linOK3_17_7 : linOK3 cases17 17 7 = true := by decide +kernel
theorem linOK3_17_8 : linOK3 cases17 17 8 = true := by decide +kernel
theorem linOK3_17_9 : linOK3 cases17 17 9 = true := by decide +kernel
theorem linOK3_17_10 : linOK3 cases17 17 10 = true := by decide +kernel
theorem linOK3_17_11 : linOK3 cases17 17 11 = true := by decide +kernel
theorem linOK3_17_12 : linOK3 cases17 17 12 = true := by decide +kernel
theorem linOK3_17_13 : linOK3 cases17 17 13 = true := by decide +kernel
theorem linOK3_17_14 : linOK3 cases17 17 14 = true := by decide +kernel
theorem threeOK_17 : threeOK cases17 17 = true := by decide +kernel

theorem not_homomesic_len_17 {m : ℕ} (pat : Equiv.Perm (Fin 17)) (adj : Fin (17 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (17 - 1), i.1 + 3 < 17 → adj i = true) ∧
      adj ⟨17 - 3, by omega⟩ = false ∧ adj ⟨17 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (17 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 15) cases17 (by omega) (by omega) killed0_17 ?_ ?_
    threeOK_17 cases17_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_17_2
    · exact quadOK3_17_3
    · exact quadOK3_17_4
    · exact quadOK3_17_5
    · exact quadOK3_17_6
    · exact quadOK3_17_7
    · exact quadOK3_17_8
    · exact quadOK3_17_9
    · exact quadOK3_17_10
    · exact quadOK3_17_11
    · exact quadOK3_17_12
    · exact quadOK3_17_13
    · exact quadOK3_17_14
    · exact quadOK3_17_15
  · intro b h1 h2
    interval_cases b
    · exact linOK3_17_1
    · exact linOK3_17_2
    · exact linOK3_17_3
    · exact linOK3_17_4
    · exact linOK3_17_5
    · exact linOK3_17_6
    · exact linOK3_17_7
    · exact linOK3_17_8
    · exact linOK3_17_9
    · exact linOK3_17_10
    · exact linOK3_17_11
    · exact linOK3_17_12
    · exact linOK3_17_13
    · exact linOK3_17_14

end LehmerHomomesy
