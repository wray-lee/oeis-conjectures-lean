import Proofs.LehmerEdge_Length

/-!
Length 15: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases15_0 : List (ℕ × ℕ × Bool) := [
  (153, 10, true), (159, 1, false), (187, 12, false), (187, 12, true), (269, 1, false), (277, 1,
  false), (285, 1, false)]

theorem cases15_0_ok : ∀ x ∈ cases15_0, edgeOK 15 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases15_1 : List (ℕ × ℕ × Bool) := [
  (286, 1, false), (287, 1, false), (295, 1, false), (303, 1, false), (341, 1, false), (349, 1,
  false), (350, 1, false), (357, 1, false), (359, 1, false)]

theorem cases15_1_ok : ∀ x ∈ cases15_1, edgeOK 15 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases15_2 : List (ℕ × ℕ × Bool) := [
  (366, 1, false), (367, 1, false), (375, 1, false), (413, 1, false), (421, 1, false), (429, 1,
  false), (430, 1, false), (431, 1, false), (439, 1, false), (447, 1, false), (485, 1, false),
  (493, 1, false)]

theorem cases15_2_ok : ∀ x ∈ cases15_2, edgeOK 15 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases15_3 : List (ℕ × ℕ × Bool) := [
  (494, 1, false), (501, 1, false), (502, 1, false), (503, 1, false)]

theorem cases15_3_ok : ∀ x ∈ cases15_3, edgeOK 15 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases15_4 : List (ℕ × ℕ × Bool) := [
  (510, 1, false), (511, 1, false), (519, 1, false), (521, 1, false), (529, 1, false), (537, 1,
  false), (539, 1, false)]

theorem cases15_4_ok : ∀ x ∈ cases15_4, edgeOK 15 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases15 : List (ℕ × ℕ × Bool) :=
  cases15_0 ++
  (cases15_1 ++
  (cases15_2 ++
  (cases15_3 ++
  (cases15_4))))

theorem cases15_ok : ∀ x ∈ cases15, edgeOK 15 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases15_0_ok,
  List.forall_mem_append.2 ⟨cases15_1_ok,
  List.forall_mem_append.2 ⟨cases15_2_ok,
  List.forall_mem_append.2 ⟨cases15_3_ok,
  cases15_4_ok⟩⟩⟩⟩

theorem killed0_15 : ∀ B < 15, killed 15 0 (B + 1) = true := by decide +kernel

theorem quadOK3_15_2 : quadOK3 cases15 15 2 = true := by decide +kernel
theorem quadOK3_15_3 : quadOK3 cases15 15 3 = true := by decide +kernel
theorem quadOK3_15_4 : quadOK3 cases15 15 4 = true := by decide +kernel
theorem quadOK3_15_5 : quadOK3 cases15 15 5 = true := by decide +kernel
theorem quadOK3_15_6 : quadOK3 cases15 15 6 = true := by decide +kernel
theorem quadOK3_15_7 : quadOK3 cases15 15 7 = true := by decide +kernel
theorem quadOK3_15_8 : quadOK3 cases15 15 8 = true := by decide +kernel
theorem quadOK3_15_9 : quadOK3 cases15 15 9 = true := by decide +kernel
theorem quadOK3_15_10 : quadOK3 cases15 15 10 = true := by decide +kernel
theorem quadOK3_15_11 : quadOK3 cases15 15 11 = true := by decide +kernel
theorem quadOK3_15_12 : quadOK3 cases15 15 12 = true := by decide +kernel
theorem quadOK3_15_13 : quadOK3 cases15 15 13 = true := by decide +kernel
theorem linOK3_15_1 : linOK3 cases15 15 1 = true := by decide +kernel
theorem linOK3_15_2 : linOK3 cases15 15 2 = true := by decide +kernel
theorem linOK3_15_3 : linOK3 cases15 15 3 = true := by decide +kernel
theorem linOK3_15_4 : linOK3 cases15 15 4 = true := by decide +kernel
theorem linOK3_15_5 : linOK3 cases15 15 5 = true := by decide +kernel
theorem linOK3_15_6 : linOK3 cases15 15 6 = true := by decide +kernel
theorem linOK3_15_7 : linOK3 cases15 15 7 = true := by decide +kernel
theorem linOK3_15_8 : linOK3 cases15 15 8 = true := by decide +kernel
theorem linOK3_15_9 : linOK3 cases15 15 9 = true := by decide +kernel
theorem linOK3_15_10 : linOK3 cases15 15 10 = true := by decide +kernel
theorem linOK3_15_11 : linOK3 cases15 15 11 = true := by decide +kernel
theorem linOK3_15_12 : linOK3 cases15 15 12 = true := by decide +kernel
theorem threeOK_15 : threeOK cases15 15 = true := by decide +kernel

theorem not_homomesic_len_15 {m : ℕ} (pat : Equiv.Perm (Fin 15)) (adj : Fin (15 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (15 - 1), i.1 + 3 < 15 → adj i = true) ∧
      adj ⟨15 - 3, by omega⟩ = false ∧ adj ⟨15 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (15 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 13) cases15 (by omega) (by omega) killed0_15 ?_ ?_
    threeOK_15 cases15_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_15_2
    · exact quadOK3_15_3
    · exact quadOK3_15_4
    · exact quadOK3_15_5
    · exact quadOK3_15_6
    · exact quadOK3_15_7
    · exact quadOK3_15_8
    · exact quadOK3_15_9
    · exact quadOK3_15_10
    · exact quadOK3_15_11
    · exact quadOK3_15_12
    · exact quadOK3_15_13
  · intro b h1 h2
    interval_cases b
    · exact linOK3_15_1
    · exact linOK3_15_2
    · exact linOK3_15_3
    · exact linOK3_15_4
    · exact linOK3_15_5
    · exact linOK3_15_6
    · exact linOK3_15_7
    · exact linOK3_15_8
    · exact linOK3_15_9
    · exact linOK3_15_10
    · exact linOK3_15_11
    · exact linOK3_15_12

end LehmerHomomesy
