import Proofs.LehmerEdge_Length

/-!
Length 16: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases16_0 : List (ℕ × ℕ × Bool) := [
  (255, 6, true)]

theorem cases16_0_0 : edgeOK1 16 255 true 6 0 = true := by decide +kernel
theorem cases16_0_1 : edgeOK1 16 255 true 6 1 = true := by decide +kernel
theorem cases16_0_2 : edgeOK1 16 255 true 6 2 = true := by decide +kernel
theorem cases16_0_3 : edgeOK1 16 255 true 6 3 = true := by decide +kernel
theorem cases16_0_4 : edgeOK1 16 255 true 6 4 = true := by decide +kernel
theorem cases16_0_5 : edgeOK1 16 255 true 6 5 = true := by decide +kernel
theorem cases16_0_6 : edgeOK1 16 255 true 6 6 = true := by decide +kernel
theorem cases16_0_7 : edgeOK1 16 255 true 6 7 = true := by decide +kernel
theorem cases16_0_8 : edgeOK1 16 255 true 6 8 = true := by decide +kernel
theorem cases16_0_9 : edgeOK1 16 255 true 6 9 = true := by decide +kernel
theorem cases16_0_10 : edgeOK1 16 255 true 6 10 = true := by decide +kernel
theorem cases16_0_11 : edgeOK1 16 255 true 6 11 = true := by decide +kernel
theorem cases16_0_12 : edgeOK1 16 255 true 6 12 = true := by decide +kernel
theorem cases16_0_13 : edgeOK1 16 255 true 6 13 = true := by decide +kernel
theorem cases16_0_14 : edgeOK1 16 255 true 6 14 = true := by decide +kernel
theorem cases16_0_15 : edgeOK1 16 255 true 6 15 = true := by decide +kernel

theorem cases16_0_ok : ∀ x ∈ cases16_0, edgeOK 16 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases16_0_0
  · exact cases16_0_1
  · exact cases16_0_2
  · exact cases16_0_3
  · exact cases16_0_4
  · exact cases16_0_5
  · exact cases16_0_6
  · exact cases16_0_7
  · exact cases16_0_8
  · exact cases16_0_9
  · exact cases16_0_10
  · exact cases16_0_11
  · exact cases16_0_12
  · exact cases16_0_13
  · exact cases16_0_14
  · exact cases16_0_15

def cases16_1 : List (ℕ × ℕ × Bool) := [
  (510, 1, false), (511, 1, false), (573, 1, false)]

theorem cases16_1_ok : ∀ x ∈ cases16_1, edgeOK 16 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases16_2 : List (ℕ × ℕ × Bool) := [
  (575, 1, false), (1530, 11, false), (1530, 11, true)]

theorem cases16_2_ok : ∀ x ∈ cases16_2, edgeOK 16 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases16 : List (ℕ × ℕ × Bool) :=
  cases16_0 ++
  (cases16_1 ++
  (cases16_2))

theorem cases16_ok : ∀ x ∈ cases16, edgeOK 16 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases16_0_ok,
  List.forall_mem_append.2 ⟨cases16_1_ok,
  cases16_2_ok⟩⟩

theorem killed0_16 : ∀ B < 16, killed 16 0 (B + 1) = true := by decide +kernel

theorem quadOK3_16_2 : quadOK3 cases16 16 2 = true := by decide +kernel
theorem quadOK3_16_3 : quadOK3 cases16 16 3 = true := by decide +kernel
theorem quadOK3_16_4 : quadOK3 cases16 16 4 = true := by decide +kernel
theorem quadOK3_16_5 : quadOK3 cases16 16 5 = true := by decide +kernel
theorem quadOK3_16_6 : quadOK3 cases16 16 6 = true := by decide +kernel
theorem quadOK3_16_7 : quadOK3 cases16 16 7 = true := by decide +kernel
theorem quadOK3_16_8 : quadOK3 cases16 16 8 = true := by decide +kernel
theorem quadOK3_16_9 : quadOK3 cases16 16 9 = true := by decide +kernel
theorem quadOK3_16_10 : quadOK3 cases16 16 10 = true := by decide +kernel
theorem quadOK3_16_11 : quadOK3 cases16 16 11 = true := by decide +kernel
theorem quadOK3_16_12 : quadOK3 cases16 16 12 = true := by decide +kernel
theorem quadOK3_16_13 : quadOK3 cases16 16 13 = true := by decide +kernel
theorem quadOK3_16_14 : quadOK3 cases16 16 14 = true := by decide +kernel
theorem linOK3_16_1 : linOK3 cases16 16 1 = true := by decide +kernel
theorem linOK3_16_2 : linOK3 cases16 16 2 = true := by decide +kernel
theorem linOK3_16_3 : linOK3 cases16 16 3 = true := by decide +kernel
theorem linOK3_16_4 : linOK3 cases16 16 4 = true := by decide +kernel
theorem linOK3_16_5 : linOK3 cases16 16 5 = true := by decide +kernel
theorem linOK3_16_6 : linOK3 cases16 16 6 = true := by decide +kernel
theorem linOK3_16_7 : linOK3 cases16 16 7 = true := by decide +kernel
theorem linOK3_16_8 : linOK3 cases16 16 8 = true := by decide +kernel
theorem linOK3_16_9 : linOK3 cases16 16 9 = true := by decide +kernel
theorem linOK3_16_10 : linOK3 cases16 16 10 = true := by decide +kernel
theorem linOK3_16_11 : linOK3 cases16 16 11 = true := by decide +kernel
theorem linOK3_16_12 : linOK3 cases16 16 12 = true := by decide +kernel
theorem linOK3_16_13 : linOK3 cases16 16 13 = true := by decide +kernel
theorem threeOK_16 : threeOK cases16 16 = true := by decide +kernel

theorem not_homomesic_len_16 {m : ℕ} (pat : Equiv.Perm (Fin 16)) (adj : Fin (16 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (16 - 1), i.1 + 3 < 16 → adj i = true) ∧
      adj ⟨16 - 3, by omega⟩ = false ∧ adj ⟨16 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (16 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 14) cases16 (by omega) (by omega) killed0_16 ?_ ?_
    threeOK_16 cases16_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_16_2
    · exact quadOK3_16_3
    · exact quadOK3_16_4
    · exact quadOK3_16_5
    · exact quadOK3_16_6
    · exact quadOK3_16_7
    · exact quadOK3_16_8
    · exact quadOK3_16_9
    · exact quadOK3_16_10
    · exact quadOK3_16_11
    · exact quadOK3_16_12
    · exact quadOK3_16_13
    · exact quadOK3_16_14
  · intro b h1 h2
    interval_cases b
    · exact linOK3_16_1
    · exact linOK3_16_2
    · exact linOK3_16_3
    · exact linOK3_16_4
    · exact linOK3_16_5
    · exact linOK3_16_6
    · exact linOK3_16_7
    · exact linOK3_16_8
    · exact linOK3_16_9
    · exact linOK3_16_10
    · exact linOK3_16_11
    · exact linOK3_16_12
    · exact linOK3_16_13

end LehmerHomomesy
