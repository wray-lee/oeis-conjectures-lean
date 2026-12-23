import Proofs.LehmerEdge_Length

/-!
Length 14: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases14_0 : List (ℕ × ℕ × Bool) := [
  (120, 7, true), (125, 1, false), (141, 1, false)]

theorem cases14_0_ok : ∀ x ∈ cases14_0, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_1 : List (ℕ × ℕ × Bool) := [
  (143, 1, false), (159, 1, false), (180, 12, false), (180, 12, true)]

theorem cases14_1_ok : ∀ x ∈ cases14_1, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_2 : List (ℕ × ℕ × Bool) := [
  (205, 1, false), (222, 1, false), (223, 1, false), (237, 1, false)]

theorem cases14_2_ok : ∀ x ∈ cases14_2, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_3 : List (ℕ × ℕ × Bool) := [
  (239, 1, false), (245, 1, false), (247, 1, false)]

theorem cases14_3_ok : ∀ x ∈ cases14_3, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_4 : List (ℕ × ℕ × Bool) := [
  (253, 1, false), (254, 1, false), (255, 1, false), (261, 1, false)]

theorem cases14_4_ok : ∀ x ∈ cases14_4, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_5 : List (ℕ × ℕ × Bool) := [
  (263, 1, false), (269, 1, false), (270, 1, false), (271, 1, false)]

theorem cases14_5_ok : ∀ x ∈ cases14_5, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_6 : List (ℕ × ℕ × Bool) := [
  (275, 11, false), (277, 1, false), (279, 1, false)]

theorem cases14_6_ok : ∀ x ∈ cases14_6, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_7 : List (ℕ × ℕ × Bool) := [
  (285, 1, false), (286, 1, false), (287, 1, false), (293, 1, false)]

theorem cases14_7_ok : ∀ x ∈ cases14_7, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_8 : List (ℕ × ℕ × Bool) := [
  (295, 1, false), (301, 1, false), (302, 1, false), (303, 1, false)]

theorem cases14_8_ok : ∀ x ∈ cases14_8, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_9 : List (ℕ × ℕ × Bool) := [
  (309, 1, false), (311, 1, false), (317, 1, false), (318, 1, false)]

theorem cases14_9_ok : ∀ x ∈ cases14_9, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_10 : List (ℕ × ℕ × Bool) := [
  (319, 1, false), (325, 1, false), (327, 1, false)]

theorem cases14_10_ok : ∀ x ∈ cases14_10, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_11 : List (ℕ × ℕ × Bool) := [
  (333, 1, false), (334, 1, false), (335, 1, false), (341, 1, false)]

theorem cases14_11_ok : ∀ x ∈ cases14_11, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_12 : List (ℕ × ℕ × Bool) := [
  (343, 1, false), (349, 1, false), (350, 1, false), (351, 1, false)]

theorem cases14_12_ok : ∀ x ∈ cases14_12, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_13 : List (ℕ × ℕ × Bool) := [
  (357, 1, false), (359, 1, false), (365, 1, false), (366, 1, false)]

theorem cases14_13_ok : ∀ x ∈ cases14_13, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_14 : List (ℕ × ℕ × Bool) := [
  (367, 1, false), (373, 1, false), (375, 1, false)]

theorem cases14_14_ok : ∀ x ∈ cases14_14, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_15 : List (ℕ × ℕ × Bool) := [
  (381, 1, false), (382, 1, false), (383, 1, false), (389, 1, false)]

theorem cases14_15_ok : ∀ x ∈ cases14_15, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_16 : List (ℕ × ℕ × Bool) := [
  (391, 1, false), (397, 1, false), (398, 1, false), (399, 1, false)]

theorem cases14_16_ok : ∀ x ∈ cases14_16, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_17 : List (ℕ × ℕ × Bool) := [
  (405, 1, false), (407, 1, false), (413, 1, false), (414, 1, false)]

theorem cases14_17_ok : ∀ x ∈ cases14_17, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_18 : List (ℕ × ℕ × Bool) := [
  (415, 1, false), (421, 1, false), (423, 1, false)]

theorem cases14_18_ok : ∀ x ∈ cases14_18, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_19 : List (ℕ × ℕ × Bool) := [
  (429, 1, false), (430, 1, false), (431, 1, false), (437, 1, false)]

theorem cases14_19_ok : ∀ x ∈ cases14_19, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_20 : List (ℕ × ℕ × Bool) := [
  (439, 1, false), (445, 1, false), (446, 1, false), (447, 1, false)]

theorem cases14_20_ok : ∀ x ∈ cases14_20, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_21 : List (ℕ × ℕ × Bool) := [
  (453, 1, false), (455, 1, false), (461, 1, false), (462, 1, false)]

theorem cases14_21_ok : ∀ x ∈ cases14_21, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_22 : List (ℕ × ℕ × Bool) := [
  (463, 1, false), (469, 1, false), (471, 1, false)]

theorem cases14_22_ok : ∀ x ∈ cases14_22, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14_23 : List (ℕ × ℕ × Bool) := [
  (477, 1, false), (478, 1, false), (479, 1, false)]

theorem cases14_23_ok : ∀ x ∈ cases14_23, edgeOK 14 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases14 : List (ℕ × ℕ × Bool) :=
  cases14_0 ++
  (cases14_1 ++
  (cases14_2 ++
  (cases14_3 ++
  (cases14_4 ++
  (cases14_5 ++
  (cases14_6 ++
  (cases14_7 ++
  (cases14_8 ++
  (cases14_9 ++
  (cases14_10 ++
  (cases14_11 ++
  (cases14_12 ++
  (cases14_13 ++
  (cases14_14 ++
  (cases14_15 ++
  (cases14_16 ++
  (cases14_17 ++
  (cases14_18 ++
  (cases14_19 ++
  (cases14_20 ++
  (cases14_21 ++
  (cases14_22 ++
  (cases14_23)))))))))))))))))))))))

theorem cases14_ok : ∀ x ∈ cases14, edgeOK 14 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases14_0_ok,
  List.forall_mem_append.2 ⟨cases14_1_ok,
  List.forall_mem_append.2 ⟨cases14_2_ok,
  List.forall_mem_append.2 ⟨cases14_3_ok,
  List.forall_mem_append.2 ⟨cases14_4_ok,
  List.forall_mem_append.2 ⟨cases14_5_ok,
  List.forall_mem_append.2 ⟨cases14_6_ok,
  List.forall_mem_append.2 ⟨cases14_7_ok,
  List.forall_mem_append.2 ⟨cases14_8_ok,
  List.forall_mem_append.2 ⟨cases14_9_ok,
  List.forall_mem_append.2 ⟨cases14_10_ok,
  List.forall_mem_append.2 ⟨cases14_11_ok,
  List.forall_mem_append.2 ⟨cases14_12_ok,
  List.forall_mem_append.2 ⟨cases14_13_ok,
  List.forall_mem_append.2 ⟨cases14_14_ok,
  List.forall_mem_append.2 ⟨cases14_15_ok,
  List.forall_mem_append.2 ⟨cases14_16_ok,
  List.forall_mem_append.2 ⟨cases14_17_ok,
  List.forall_mem_append.2 ⟨cases14_18_ok,
  List.forall_mem_append.2 ⟨cases14_19_ok,
  List.forall_mem_append.2 ⟨cases14_20_ok,
  List.forall_mem_append.2 ⟨cases14_21_ok,
  List.forall_mem_append.2 ⟨cases14_22_ok,
  cases14_23_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_14 : ∀ B < 14, killed 14 0 (B + 1) = true := by decide +kernel

theorem quadOK3_14_2 : quadOK3 cases14 14 2 = true := by decide +kernel
theorem quadOK3_14_3 : quadOK3 cases14 14 3 = true := by decide +kernel
theorem quadOK3_14_4 : quadOK3 cases14 14 4 = true := by decide +kernel
theorem quadOK3_14_5 : quadOK3 cases14 14 5 = true := by decide +kernel
theorem quadOK3_14_6 : quadOK3 cases14 14 6 = true := by decide +kernel
theorem quadOK3_14_7 : quadOK3 cases14 14 7 = true := by decide +kernel
theorem quadOK3_14_8 : quadOK3 cases14 14 8 = true := by decide +kernel
theorem quadOK3_14_9 : quadOK3 cases14 14 9 = true := by decide +kernel
theorem quadOK3_14_10 : quadOK3 cases14 14 10 = true := by decide +kernel
theorem quadOK3_14_11 : quadOK3 cases14 14 11 = true := by decide +kernel
theorem quadOK3_14_12 : quadOK3 cases14 14 12 = true := by decide +kernel
theorem linOK3_14_1 : linOK3 cases14 14 1 = true := by decide +kernel
theorem linOK3_14_2 : linOK3 cases14 14 2 = true := by decide +kernel
theorem linOK3_14_3 : linOK3 cases14 14 3 = true := by decide +kernel
theorem linOK3_14_4 : linOK3 cases14 14 4 = true := by decide +kernel
theorem linOK3_14_5 : linOK3 cases14 14 5 = true := by decide +kernel
theorem linOK3_14_6 : linOK3 cases14 14 6 = true := by decide +kernel
theorem linOK3_14_7 : linOK3 cases14 14 7 = true := by decide +kernel
theorem linOK3_14_8 : linOK3 cases14 14 8 = true := by decide +kernel
theorem linOK3_14_9 : linOK3 cases14 14 9 = true := by decide +kernel
theorem linOK3_14_10 : linOK3 cases14 14 10 = true := by decide +kernel
theorem linOK3_14_11 : linOK3 cases14 14 11 = true := by decide +kernel
theorem threeOK_14 : threeOK cases14 14 = true := by decide +kernel

theorem not_homomesic_len_14 {m : ℕ} (pat : Equiv.Perm (Fin 14)) (adj : Fin (14 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (14 - 1), i.1 + 3 < 14 → adj i = true) ∧
      adj ⟨14 - 3, by omega⟩ = false ∧ adj ⟨14 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (14 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 12) cases14 (by omega) (by omega) killed0_14 ?_ ?_
    threeOK_14 cases14_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_14_2
    · exact quadOK3_14_3
    · exact quadOK3_14_4
    · exact quadOK3_14_5
    · exact quadOK3_14_6
    · exact quadOK3_14_7
    · exact quadOK3_14_8
    · exact quadOK3_14_9
    · exact quadOK3_14_10
    · exact quadOK3_14_11
    · exact quadOK3_14_12
  · intro b h1 h2
    interval_cases b
    · exact linOK3_14_1
    · exact linOK3_14_2
    · exact linOK3_14_3
    · exact linOK3_14_4
    · exact linOK3_14_5
    · exact linOK3_14_6
    · exact linOK3_14_7
    · exact linOK3_14_8
    · exact linOK3_14_9
    · exact linOK3_14_10
    · exact linOK3_14_11

end LehmerHomomesy
