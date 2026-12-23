import Proofs.LehmerEdge_Length

/-!
Length 12: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases12_0 : List (ℕ × ℕ × Bool) := [
  (91, 4, true)]

theorem cases12_0_0 : edgeOK1 12 91 true 4 0 = true := by decide +kernel
theorem cases12_0_1 : edgeOK1 12 91 true 4 1 = true := by decide +kernel
theorem cases12_0_2 : edgeOK1 12 91 true 4 2 = true := by decide +kernel
theorem cases12_0_3 : edgeOK1 12 91 true 4 3 = true := by decide +kernel
theorem cases12_0_4 : edgeOK1 12 91 true 4 4 = true := by decide +kernel
theorem cases12_0_5 : edgeOK1 12 91 true 4 5 = true := by decide +kernel
theorem cases12_0_6 : edgeOK1 12 91 true 4 6 = true := by decide +kernel
theorem cases12_0_7 : edgeOK1 12 91 true 4 7 = true := by decide +kernel
theorem cases12_0_8 : edgeOK1 12 91 true 4 8 = true := by decide +kernel
theorem cases12_0_9 : edgeOK1 12 91 true 4 9 = true := by decide +kernel
theorem cases12_0_10 : edgeOK1 12 91 true 4 10 = true := by decide +kernel
theorem cases12_0_11 : edgeOK1 12 91 true 4 11 = true := by decide +kernel

theorem cases12_0_ok : ∀ x ∈ cases12_0, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases12_0_0
  · exact cases12_0_1
  · exact cases12_0_2
  · exact cases12_0_3
  · exact cases12_0_4
  · exact cases12_0_5
  · exact cases12_0_6
  · exact cases12_0_7
  · exact cases12_0_8
  · exact cases12_0_9
  · exact cases12_0_10
  · exact cases12_0_11

def cases12_1 : List (ℕ × ℕ × Bool) := [
  (91, 10, true)]

theorem cases12_1_0 : edgeOK1 12 91 true 10 0 = true := by decide +kernel
theorem cases12_1_1 : edgeOK1 12 91 true 10 1 = true := by decide +kernel
theorem cases12_1_2 : edgeOK1 12 91 true 10 2 = true := by decide +kernel
theorem cases12_1_3 : edgeOK1 12 91 true 10 3 = true := by decide +kernel
theorem cases12_1_4 : edgeOK1 12 91 true 10 4 = true := by decide +kernel
theorem cases12_1_5 : edgeOK1 12 91 true 10 5 = true := by decide +kernel
theorem cases12_1_6 : edgeOK1 12 91 true 10 6 = true := by decide +kernel
theorem cases12_1_7 : edgeOK1 12 91 true 10 7 = true := by decide +kernel
theorem cases12_1_8 : edgeOK1 12 91 true 10 8 = true := by decide +kernel
theorem cases12_1_9 : edgeOK1 12 91 true 10 9 = true := by decide +kernel
theorem cases12_1_10 : edgeOK1 12 91 true 10 10 = true := by decide +kernel
theorem cases12_1_11 : edgeOK1 12 91 true 10 11 = true := by decide +kernel

theorem cases12_1_ok : ∀ x ∈ cases12_1, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases12_1_0
  · exact cases12_1_1
  · exact cases12_1_2
  · exact cases12_1_3
  · exact cases12_1_4
  · exact cases12_1_5
  · exact cases12_1_6
  · exact cases12_1_7
  · exact cases12_1_8
  · exact cases12_1_9
  · exact cases12_1_10
  · exact cases12_1_11

def cases12_2 : List (ℕ × ℕ × Bool) := [
  (105, 6, true)]

theorem cases12_2_0 : edgeOK1 12 105 true 6 0 = true := by decide +kernel
theorem cases12_2_1 : edgeOK1 12 105 true 6 1 = true := by decide +kernel
theorem cases12_2_2 : edgeOK1 12 105 true 6 2 = true := by decide +kernel
theorem cases12_2_3 : edgeOK1 12 105 true 6 3 = true := by decide +kernel
theorem cases12_2_4 : edgeOK1 12 105 true 6 4 = true := by decide +kernel
theorem cases12_2_5 : edgeOK1 12 105 true 6 5 = true := by decide +kernel
theorem cases12_2_6 : edgeOK1 12 105 true 6 6 = true := by decide +kernel
theorem cases12_2_7 : edgeOK1 12 105 true 6 7 = true := by decide +kernel
theorem cases12_2_8 : edgeOK1 12 105 true 6 8 = true := by decide +kernel
theorem cases12_2_9 : edgeOK1 12 105 true 6 9 = true := by decide +kernel
theorem cases12_2_10 : edgeOK1 12 105 true 6 10 = true := by decide +kernel
theorem cases12_2_11 : edgeOK1 12 105 true 6 11 = true := by decide +kernel

theorem cases12_2_ok : ∀ x ∈ cases12_2, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases12_2_0
  · exact cases12_2_1
  · exact cases12_2_2
  · exact cases12_2_3
  · exact cases12_2_4
  · exact cases12_2_5
  · exact cases12_2_6
  · exact cases12_2_7
  · exact cases12_2_8
  · exact cases12_2_9
  · exact cases12_2_10
  · exact cases12_2_11

def cases12_3 : List (ℕ × ℕ × Bool) := [
  (79, 1, false), (91, 3, false), (91, 9, false), (125, 1, false), (126, 9, false)]

theorem cases12_3_ok : ∀ x ∈ cases12_3, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_4 : List (ℕ × ℕ × Bool) := [
  (126, 9, true), (126, 10, false), (126, 10, true), (133, 1, false), (141, 1, false), (142, 1,
  false)]

theorem cases12_4_ok : ∀ x ∈ cases12_4, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_5 : List (ℕ × ℕ × Bool) := [
  (195, 6, true)]

theorem cases12_5_0 : edgeOK1 12 195 true 6 0 = true := by decide +kernel
theorem cases12_5_1 : edgeOK1 12 195 true 6 1 = true := by decide +kernel
theorem cases12_5_2 : edgeOK1 12 195 true 6 2 = true := by decide +kernel
theorem cases12_5_3 : edgeOK1 12 195 true 6 3 = true := by decide +kernel
theorem cases12_5_4 : edgeOK1 12 195 true 6 4 = true := by decide +kernel
theorem cases12_5_5 : edgeOK1 12 195 true 6 5 = true := by decide +kernel
theorem cases12_5_6 : edgeOK1 12 195 true 6 6 = true := by decide +kernel
theorem cases12_5_7 : edgeOK1 12 195 true 6 7 = true := by decide +kernel
theorem cases12_5_8 : edgeOK1 12 195 true 6 8 = true := by decide +kernel
theorem cases12_5_9 : edgeOK1 12 195 true 6 9 = true := by decide +kernel
theorem cases12_5_10 : edgeOK1 12 195 true 6 10 = true := by decide +kernel
theorem cases12_5_11 : edgeOK1 12 195 true 6 11 = true := by decide +kernel

theorem cases12_5_ok : ∀ x ∈ cases12_5, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases12_5_0
  · exact cases12_5_1
  · exact cases12_5_2
  · exact cases12_5_3
  · exact cases12_5_4
  · exact cases12_5_5
  · exact cases12_5_6
  · exact cases12_5_7
  · exact cases12_5_8
  · exact cases12_5_9
  · exact cases12_5_10
  · exact cases12_5_11

def cases12_6 : List (ℕ × ℕ × Bool) := [
  (143, 1, false), (151, 1, false), (159, 1, false), (197, 1, false)]

theorem cases12_6_ok : ∀ x ∈ cases12_6, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_7 : List (ℕ × ℕ × Bool) := [
  (205, 1, false), (206, 1, false), (213, 1, false), (215, 1, false), (222, 1, false), (223, 1,
  false)]

theorem cases12_7_ok : ∀ x ∈ cases12_7, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_8 : List (ℕ × ℕ × Bool) := [
  (231, 1, false), (237, 1, false), (238, 1, false), (239, 1, false), (245, 1, false), (246, 1,
  false)]

theorem cases12_8_ok : ∀ x ∈ cases12_8, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_9 : List (ℕ × ℕ × Bool) := [
  (247, 1, false), (249, 1, false), (251, 1, false), (253, 1, false), (254, 1, false)]

theorem cases12_9_ok : ∀ x ∈ cases12_9, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_10 : List (ℕ × ℕ × Bool) := [
  (255, 1, false), (257, 1, false), (259, 1, false), (261, 1, false), (262, 1, false)]

theorem cases12_10_ok : ∀ x ∈ cases12_10, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_11 : List (ℕ × ℕ × Bool) := [
  (263, 1, false), (265, 1, false), (267, 1, false), (269, 1, false), (270, 1, false)]

theorem cases12_11_ok : ∀ x ∈ cases12_11, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_12 : List (ℕ × ℕ × Bool) := [
  (273, 10, true)]

theorem cases12_12_0 : edgeOK1 12 273 true 10 0 = true := by decide +kernel
theorem cases12_12_1 : edgeOK1 12 273 true 10 1 = true := by decide +kernel
theorem cases12_12_2 : edgeOK1 12 273 true 10 2 = true := by decide +kernel
theorem cases12_12_3 : edgeOK1 12 273 true 10 3 = true := by decide +kernel
theorem cases12_12_4 : edgeOK1 12 273 true 10 4 = true := by decide +kernel
theorem cases12_12_5 : edgeOK1 12 273 true 10 5 = true := by decide +kernel
theorem cases12_12_6 : edgeOK1 12 273 true 10 6 = true := by decide +kernel
theorem cases12_12_7 : edgeOK1 12 273 true 10 7 = true := by decide +kernel
theorem cases12_12_8 : edgeOK1 12 273 true 10 8 = true := by decide +kernel
theorem cases12_12_9 : edgeOK1 12 273 true 10 9 = true := by decide +kernel
theorem cases12_12_10 : edgeOK1 12 273 true 10 10 = true := by decide +kernel
theorem cases12_12_11 : edgeOK1 12 273 true 10 11 = true := by decide +kernel

theorem cases12_12_ok : ∀ x ∈ cases12_12, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases12_12_0
  · exact cases12_12_1
  · exact cases12_12_2
  · exact cases12_12_3
  · exact cases12_12_4
  · exact cases12_12_5
  · exact cases12_12_6
  · exact cases12_12_7
  · exact cases12_12_8
  · exact cases12_12_9
  · exact cases12_12_10
  · exact cases12_12_11

def cases12_13 : List (ℕ × ℕ × Bool) := [
  (271, 1, false), (273, 1, false), (275, 1, false), (277, 1, false), (278, 1, false)]

theorem cases12_13_ok : ∀ x ∈ cases12_13, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_14 : List (ℕ × ℕ × Bool) := [
  (279, 1, false), (281, 1, false), (283, 1, false), (285, 1, false), (286, 1, false)]

theorem cases12_14_ok : ∀ x ∈ cases12_14, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_15 : List (ℕ × ℕ × Bool) := [
  (287, 1, false), (289, 1, false), (291, 1, false), (293, 1, false), (294, 1, false)]

theorem cases12_15_ok : ∀ x ∈ cases12_15, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_16 : List (ℕ × ℕ × Bool) := [
  (295, 1, false), (297, 1, false), (299, 1, false), (301, 1, false), (302, 1, false)]

theorem cases12_16_ok : ∀ x ∈ cases12_16, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_17 : List (ℕ × ℕ × Bool) := [
  (303, 1, false), (305, 1, false), (307, 1, false), (309, 1, false), (310, 1, false)]

theorem cases12_17_ok : ∀ x ∈ cases12_17, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_18 : List (ℕ × ℕ × Bool) := [
  (311, 1, false), (313, 1, false), (315, 1, false), (317, 1, false), (318, 1, false)]

theorem cases12_18_ok : ∀ x ∈ cases12_18, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_19 : List (ℕ × ℕ × Bool) := [
  (319, 1, false), (321, 1, false), (323, 1, false), (325, 1, false), (326, 1, false)]

theorem cases12_19_ok : ∀ x ∈ cases12_19, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_20 : List (ℕ × ℕ × Bool) := [
  (327, 1, false), (329, 1, false), (331, 1, false), (333, 1, false), (334, 1, false)]

theorem cases12_20_ok : ∀ x ∈ cases12_20, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_21 : List (ℕ × ℕ × Bool) := [
  (335, 1, false), (337, 1, false), (339, 1, false), (341, 1, false), (342, 1, false)]

theorem cases12_21_ok : ∀ x ∈ cases12_21, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_22 : List (ℕ × ℕ × Bool) := [
  (343, 1, false), (345, 1, false), (347, 1, false), (349, 1, false), (350, 1, false)]

theorem cases12_22_ok : ∀ x ∈ cases12_22, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_23 : List (ℕ × ℕ × Bool) := [
  (351, 1, false), (353, 1, false), (355, 1, false), (357, 1, false), (358, 1, false)]

theorem cases12_23_ok : ∀ x ∈ cases12_23, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_24 : List (ℕ × ℕ × Bool) := [
  (359, 1, false), (361, 1, false), (363, 1, false), (364, 4, true)]

theorem cases12_24_ok : ∀ x ∈ cases12_24, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12_25 : List (ℕ × ℕ × Bool) := [
  (365, 1, false), (546, 10, true), (1092, 4, true)]

theorem cases12_25_ok : ∀ x ∈ cases12_25, edgeOK 12 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases12 : List (ℕ × ℕ × Bool) :=
  cases12_0 ++
  (cases12_1 ++
  (cases12_2 ++
  (cases12_3 ++
  (cases12_4 ++
  (cases12_5 ++
  (cases12_6 ++
  (cases12_7 ++
  (cases12_8 ++
  (cases12_9 ++
  (cases12_10 ++
  (cases12_11 ++
  (cases12_12 ++
  (cases12_13 ++
  (cases12_14 ++
  (cases12_15 ++
  (cases12_16 ++
  (cases12_17 ++
  (cases12_18 ++
  (cases12_19 ++
  (cases12_20 ++
  (cases12_21 ++
  (cases12_22 ++
  (cases12_23 ++
  (cases12_24 ++
  (cases12_25)))))))))))))))))))))))))

theorem cases12_ok : ∀ x ∈ cases12, edgeOK 12 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases12_0_ok,
  List.forall_mem_append.2 ⟨cases12_1_ok,
  List.forall_mem_append.2 ⟨cases12_2_ok,
  List.forall_mem_append.2 ⟨cases12_3_ok,
  List.forall_mem_append.2 ⟨cases12_4_ok,
  List.forall_mem_append.2 ⟨cases12_5_ok,
  List.forall_mem_append.2 ⟨cases12_6_ok,
  List.forall_mem_append.2 ⟨cases12_7_ok,
  List.forall_mem_append.2 ⟨cases12_8_ok,
  List.forall_mem_append.2 ⟨cases12_9_ok,
  List.forall_mem_append.2 ⟨cases12_10_ok,
  List.forall_mem_append.2 ⟨cases12_11_ok,
  List.forall_mem_append.2 ⟨cases12_12_ok,
  List.forall_mem_append.2 ⟨cases12_13_ok,
  List.forall_mem_append.2 ⟨cases12_14_ok,
  List.forall_mem_append.2 ⟨cases12_15_ok,
  List.forall_mem_append.2 ⟨cases12_16_ok,
  List.forall_mem_append.2 ⟨cases12_17_ok,
  List.forall_mem_append.2 ⟨cases12_18_ok,
  List.forall_mem_append.2 ⟨cases12_19_ok,
  List.forall_mem_append.2 ⟨cases12_20_ok,
  List.forall_mem_append.2 ⟨cases12_21_ok,
  List.forall_mem_append.2 ⟨cases12_22_ok,
  List.forall_mem_append.2 ⟨cases12_23_ok,
  List.forall_mem_append.2 ⟨cases12_24_ok,
  cases12_25_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_12 : ∀ B < 12, killed 12 0 (B + 1) = true := by decide +kernel

theorem quadOK3_12_2 : quadOK3 cases12 12 2 = true := by decide +kernel
theorem quadOK3_12_3 : quadOK3 cases12 12 3 = true := by decide +kernel
theorem quadOK3_12_4 : quadOK3 cases12 12 4 = true := by decide +kernel
theorem quadOK3_12_5 : quadOK3 cases12 12 5 = true := by decide +kernel
theorem quadOK3_12_6 : quadOK3 cases12 12 6 = true := by decide +kernel
theorem quadOK3_12_7 : quadOK3 cases12 12 7 = true := by decide +kernel
theorem quadOK3_12_8 : quadOK3 cases12 12 8 = true := by decide +kernel
theorem quadOK3_12_9 : quadOK3 cases12 12 9 = true := by decide +kernel
theorem quadOK3_12_10 : quadOK3 cases12 12 10 = true := by decide +kernel
theorem linOK3_12_1 : linOK3 cases12 12 1 = true := by decide +kernel
theorem linOK3_12_2 : linOK3 cases12 12 2 = true := by decide +kernel
theorem linOK3_12_3 : linOK3 cases12 12 3 = true := by decide +kernel
theorem linOK3_12_4 : linOK3 cases12 12 4 = true := by decide +kernel
theorem linOK3_12_5 : linOK3 cases12 12 5 = true := by decide +kernel
theorem linOK3_12_6 : linOK3 cases12 12 6 = true := by decide +kernel
theorem linOK3_12_7 : linOK3 cases12 12 7 = true := by decide +kernel
theorem linOK3_12_8 : linOK3 cases12 12 8 = true := by decide +kernel
theorem linOK3_12_9 : linOK3 cases12 12 9 = true := by decide +kernel
theorem threeOK_12 : threeOK cases12 12 = true := by decide +kernel

theorem not_homomesic_len_12 {m : ℕ} (pat : Equiv.Perm (Fin 12)) (adj : Fin (12 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (12 - 1), i.1 + 3 < 12 → adj i = true) ∧
      adj ⟨12 - 3, by omega⟩ = false ∧ adj ⟨12 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (12 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 10) cases12 (by omega) (by omega) killed0_12 ?_ ?_
    threeOK_12 cases12_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_12_2
    · exact quadOK3_12_3
    · exact quadOK3_12_4
    · exact quadOK3_12_5
    · exact quadOK3_12_6
    · exact quadOK3_12_7
    · exact quadOK3_12_8
    · exact quadOK3_12_9
    · exact quadOK3_12_10
  · intro b h1 h2
    interval_cases b
    · exact linOK3_12_1
    · exact linOK3_12_2
    · exact linOK3_12_3
    · exact linOK3_12_4
    · exact linOK3_12_5
    · exact linOK3_12_6
    · exact linOK3_12_7
    · exact linOK3_12_8
    · exact linOK3_12_9

end LehmerHomomesy
