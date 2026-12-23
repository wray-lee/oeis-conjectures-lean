import Proofs.LehmerEdge_Length

/-!
Length 13: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases13_0 : List (ℕ × ℕ × Bool) := [
  (25, 5, false), (25, 6, true), (75, 6, true), (75, 11, false), (79, 1, false), (105, 6, true),
  (125, 1, false)]

theorem cases13_0_ok : ∀ x ∈ cases13_0, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_1 : List (ℕ × ℕ × Bool) := [
  (126, 9, true)]

theorem cases13_1_0 : edgeOK1 13 126 true 9 0 = true := by decide +kernel
theorem cases13_1_1 : edgeOK1 13 126 true 9 1 = true := by decide +kernel
theorem cases13_1_2 : edgeOK1 13 126 true 9 2 = true := by decide +kernel
theorem cases13_1_3 : edgeOK1 13 126 true 9 3 = true := by decide +kernel
theorem cases13_1_4 : edgeOK1 13 126 true 9 4 = true := by decide +kernel
theorem cases13_1_5 : edgeOK1 13 126 true 9 5 = true := by decide +kernel
theorem cases13_1_6 : edgeOK1 13 126 true 9 6 = true := by decide +kernel
theorem cases13_1_7 : edgeOK1 13 126 true 9 7 = true := by decide +kernel
theorem cases13_1_8 : edgeOK1 13 126 true 9 8 = true := by decide +kernel
theorem cases13_1_9 : edgeOK1 13 126 true 9 9 = true := by decide +kernel
theorem cases13_1_10 : edgeOK1 13 126 true 9 10 = true := by decide +kernel
theorem cases13_1_11 : edgeOK1 13 126 true 9 11 = true := by decide +kernel
theorem cases13_1_12 : edgeOK1 13 126 true 9 12 = true := by decide +kernel

theorem cases13_1_ok : ∀ x ∈ cases13_1, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_1_0
  · exact cases13_1_1
  · exact cases13_1_2
  · exact cases13_1_3
  · exact cases13_1_4
  · exact cases13_1_5
  · exact cases13_1_6
  · exact cases13_1_7
  · exact cases13_1_8
  · exact cases13_1_9
  · exact cases13_1_10
  · exact cases13_1_11
  · exact cases13_1_12

def cases13_2 : List (ℕ × ℕ × Bool) := [
  (126, 10, true)]

theorem cases13_2_0 : edgeOK1 13 126 true 10 0 = true := by decide +kernel
theorem cases13_2_1 : edgeOK1 13 126 true 10 1 = true := by decide +kernel
theorem cases13_2_2 : edgeOK1 13 126 true 10 2 = true := by decide +kernel
theorem cases13_2_3 : edgeOK1 13 126 true 10 3 = true := by decide +kernel
theorem cases13_2_4 : edgeOK1 13 126 true 10 4 = true := by decide +kernel
theorem cases13_2_5 : edgeOK1 13 126 true 10 5 = true := by decide +kernel
theorem cases13_2_6 : edgeOK1 13 126 true 10 6 = true := by decide +kernel
theorem cases13_2_7 : edgeOK1 13 126 true 10 7 = true := by decide +kernel
theorem cases13_2_8 : edgeOK1 13 126 true 10 8 = true := by decide +kernel
theorem cases13_2_9 : edgeOK1 13 126 true 10 9 = true := by decide +kernel
theorem cases13_2_10 : edgeOK1 13 126 true 10 10 = true := by decide +kernel
theorem cases13_2_11 : edgeOK1 13 126 true 10 11 = true := by decide +kernel
theorem cases13_2_12 : edgeOK1 13 126 true 10 12 = true := by decide +kernel

theorem cases13_2_ok : ∀ x ∈ cases13_2, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_2_0
  · exact cases13_2_1
  · exact cases13_2_2
  · exact cases13_2_3
  · exact cases13_2_4
  · exact cases13_2_5
  · exact cases13_2_6
  · exact cases13_2_7
  · exact cases13_2_8
  · exact cases13_2_9
  · exact cases13_2_10
  · exact cases13_2_11
  · exact cases13_2_12

def cases13_3 : List (ℕ × ℕ × Bool) := [
  (126, 7, false), (126, 9, false), (126, 10, false), (133, 1, false), (141, 1, false)]

theorem cases13_3_ok : ∀ x ∈ cases13_3, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_4 : List (ℕ × ℕ × Bool) := [
  (142, 1, false), (143, 1, false), (150, 10, false), (151, 1, false), (159, 1, false), (175, 6,
  true)]

theorem cases13_4_ok : ∀ x ∈ cases13_4, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_5 : List (ℕ × ℕ × Bool) := [
  (175, 10, true), (197, 1, false), (205, 1, false), (206, 1, false), (213, 1, false), (215, 1,
  false), (222, 1, false), (223, 1, false), (231, 1, false), (237, 1, false)]

theorem cases13_5_ok : ∀ x ∈ cases13_5, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_6 : List (ℕ × ℕ × Bool) := [
  (252, 4, true)]

theorem cases13_6_0 : edgeOK1 13 252 true 4 0 = true := by decide +kernel
theorem cases13_6_1 : edgeOK1 13 252 true 4 1 = true := by decide +kernel
theorem cases13_6_2 : edgeOK1 13 252 true 4 2 = true := by decide +kernel
theorem cases13_6_3 : edgeOK1 13 252 true 4 3 = true := by decide +kernel
theorem cases13_6_4 : edgeOK1 13 252 true 4 4 = true := by decide +kernel
theorem cases13_6_5 : edgeOK1 13 252 true 4 5 = true := by decide +kernel
theorem cases13_6_6 : edgeOK1 13 252 true 4 6 = true := by decide +kernel
theorem cases13_6_7 : edgeOK1 13 252 true 4 7 = true := by decide +kernel
theorem cases13_6_8 : edgeOK1 13 252 true 4 8 = true := by decide +kernel
theorem cases13_6_9 : edgeOK1 13 252 true 4 9 = true := by decide +kernel
theorem cases13_6_10 : edgeOK1 13 252 true 4 10 = true := by decide +kernel
theorem cases13_6_11 : edgeOK1 13 252 true 4 11 = true := by decide +kernel
theorem cases13_6_12 : edgeOK1 13 252 true 4 12 = true := by decide +kernel

theorem cases13_6_ok : ∀ x ∈ cases13_6, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_6_0
  · exact cases13_6_1
  · exact cases13_6_2
  · exact cases13_6_3
  · exact cases13_6_4
  · exact cases13_6_5
  · exact cases13_6_6
  · exact cases13_6_7
  · exact cases13_6_8
  · exact cases13_6_9
  · exact cases13_6_10
  · exact cases13_6_11
  · exact cases13_6_12

def cases13_7 : List (ℕ × ℕ × Bool) := [
  (238, 1, false), (239, 1, false), (243, 1, false), (245, 1, false), (246, 1, false), (247, 1,
  false), (249, 1, false), (251, 1, false), (253, 1, false), (254, 1, false), (255, 1, false),
  (257, 1, false), (259, 1, false), (261, 1, false)]

theorem cases13_7_ok : ∀ x ∈ cases13_7, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_8 : List (ℕ × ℕ × Bool) := [
  (262, 1, false), (263, 1, false), (265, 1, false), (267, 1, false), (269, 1, false), (270, 1,
  false), (271, 1, false), (273, 1, false), (275, 1, false), (277, 1, false), (278, 1, false),
  (279, 1, false)]

theorem cases13_8_ok : ∀ x ∈ cases13_8, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_9 : List (ℕ × ℕ × Bool) := [
  (280, 8, true)]

theorem cases13_9_0 : edgeOK1 13 280 true 8 0 = true := by decide +kernel
theorem cases13_9_1 : edgeOK1 13 280 true 8 1 = true := by decide +kernel
theorem cases13_9_2 : edgeOK1 13 280 true 8 2 = true := by decide +kernel
theorem cases13_9_3 : edgeOK1 13 280 true 8 3 = true := by decide +kernel
theorem cases13_9_4 : edgeOK1 13 280 true 8 4 = true := by decide +kernel
theorem cases13_9_5 : edgeOK1 13 280 true 8 5 = true := by decide +kernel
theorem cases13_9_6 : edgeOK1 13 280 true 8 6 = true := by decide +kernel
theorem cases13_9_7 : edgeOK1 13 280 true 8 7 = true := by decide +kernel
theorem cases13_9_8 : edgeOK1 13 280 true 8 8 = true := by decide +kernel
theorem cases13_9_9 : edgeOK1 13 280 true 8 9 = true := by decide +kernel
theorem cases13_9_10 : edgeOK1 13 280 true 8 10 = true := by decide +kernel
theorem cases13_9_11 : edgeOK1 13 280 true 8 11 = true := by decide +kernel
theorem cases13_9_12 : edgeOK1 13 280 true 8 12 = true := by decide +kernel

theorem cases13_9_ok : ∀ x ∈ cases13_9, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_9_0
  · exact cases13_9_1
  · exact cases13_9_2
  · exact cases13_9_3
  · exact cases13_9_4
  · exact cases13_9_5
  · exact cases13_9_6
  · exact cases13_9_7
  · exact cases13_9_8
  · exact cases13_9_9
  · exact cases13_9_10
  · exact cases13_9_11
  · exact cases13_9_12

def cases13_10 : List (ℕ × ℕ × Bool) := [
  (280, 9, true)]

theorem cases13_10_0 : edgeOK1 13 280 true 9 0 = true := by decide +kernel
theorem cases13_10_1 : edgeOK1 13 280 true 9 1 = true := by decide +kernel
theorem cases13_10_2 : edgeOK1 13 280 true 9 2 = true := by decide +kernel
theorem cases13_10_3 : edgeOK1 13 280 true 9 3 = true := by decide +kernel
theorem cases13_10_4 : edgeOK1 13 280 true 9 4 = true := by decide +kernel
theorem cases13_10_5 : edgeOK1 13 280 true 9 5 = true := by decide +kernel
theorem cases13_10_6 : edgeOK1 13 280 true 9 6 = true := by decide +kernel
theorem cases13_10_7 : edgeOK1 13 280 true 9 7 = true := by decide +kernel
theorem cases13_10_8 : edgeOK1 13 280 true 9 8 = true := by decide +kernel
theorem cases13_10_9 : edgeOK1 13 280 true 9 9 = true := by decide +kernel
theorem cases13_10_10 : edgeOK1 13 280 true 9 10 = true := by decide +kernel
theorem cases13_10_11 : edgeOK1 13 280 true 9 11 = true := by decide +kernel
theorem cases13_10_12 : edgeOK1 13 280 true 9 12 = true := by decide +kernel

theorem cases13_10_ok : ∀ x ∈ cases13_10, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_10_0
  · exact cases13_10_1
  · exact cases13_10_2
  · exact cases13_10_3
  · exact cases13_10_4
  · exact cases13_10_5
  · exact cases13_10_6
  · exact cases13_10_7
  · exact cases13_10_8
  · exact cases13_10_9
  · exact cases13_10_10
  · exact cases13_10_11
  · exact cases13_10_12

def cases13_11 : List (ℕ × ℕ × Bool) := [
  (280, 8, false), (280, 9, false), (281, 1, false), (283, 1, false), (285, 1, false), (286, 1,
  false), (287, 1, false), (289, 1, false), (291, 1, false), (293, 1, false)]

theorem cases13_11_ok : ∀ x ∈ cases13_11, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_12 : List (ℕ × ℕ × Bool) := [
  (294, 1, false), (295, 1, false), (297, 1, false), (299, 1, false), (301, 1, false), (302, 1,
  false), (303, 1, false), (305, 1, false), (307, 1, false), (309, 1, false), (310, 1, false),
  (311, 1, false), (313, 1, false), (315, 1, false), (315, 3, false)]

theorem cases13_12_ok : ∀ x ∈ cases13_12, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_13 : List (ℕ × ℕ × Bool) := [
  (315, 4, true), (317, 1, false), (318, 1, false), (319, 1, false), (321, 1, false), (323, 1,
  false), (325, 1, false), (326, 1, false), (327, 1, false), (329, 1, false), (331, 1, false),
  (333, 1, false)]

theorem cases13_13_ok : ∀ x ∈ cases13_13, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_14 : List (ℕ × ℕ × Bool) := [
  (334, 1, false), (335, 1, false), (337, 1, false), (339, 1, false), (341, 1, false), (342, 1,
  false), (343, 1, false), (345, 1, false), (347, 1, false), (349, 1, false), (350, 1, false),
  (351, 1, false), (353, 1, false), (355, 1, false), (357, 1, false)]

theorem cases13_14_ok : ∀ x ∈ cases13_14, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_15 : List (ℕ × ℕ × Bool) := [
  (358, 1, false), (359, 1, false), (361, 1, false), (363, 1, false), (365, 1, false), (366, 1,
  false), (367, 1, false), (369, 1, false), (371, 1, false), (373, 1, false), (374, 1, false),
  (375, 1, false), (377, 1, false), (379, 1, false), (381, 1, false)]

theorem cases13_15_ok : ∀ x ∈ cases13_15, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_16 : List (ℕ × ℕ × Bool) := [
  (382, 1, false), (383, 1, false), (385, 1, false), (387, 1, false), (389, 1, false), (390, 1,
  false), (391, 1, false), (393, 1, false), (395, 1, false), (397, 1, false), (398, 1, false),
  (399, 1, false), (401, 1, false), (403, 1, false), (405, 1, false)]

theorem cases13_16_ok : ∀ x ∈ cases13_16, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13_17 : List (ℕ × ℕ × Bool) := [
  (630, 3, true)]

theorem cases13_17_0 : edgeOK1 13 630 true 3 0 = true := by decide +kernel
theorem cases13_17_1 : edgeOK1 13 630 true 3 1 = true := by decide +kernel
theorem cases13_17_2 : edgeOK1 13 630 true 3 2 = true := by decide +kernel
theorem cases13_17_3 : edgeOK1 13 630 true 3 3 = true := by decide +kernel
theorem cases13_17_4 : edgeOK1 13 630 true 3 4 = true := by decide +kernel
theorem cases13_17_5 : edgeOK1 13 630 true 3 5 = true := by decide +kernel
theorem cases13_17_6 : edgeOK1 13 630 true 3 6 = true := by decide +kernel
theorem cases13_17_7 : edgeOK1 13 630 true 3 7 = true := by decide +kernel
theorem cases13_17_8 : edgeOK1 13 630 true 3 8 = true := by decide +kernel
theorem cases13_17_9 : edgeOK1 13 630 true 3 9 = true := by decide +kernel
theorem cases13_17_10 : edgeOK1 13 630 true 3 10 = true := by decide +kernel
theorem cases13_17_11 : edgeOK1 13 630 true 3 11 = true := by decide +kernel
theorem cases13_17_12 : edgeOK1 13 630 true 3 12 = true := by decide +kernel

theorem cases13_17_ok : ∀ x ∈ cases13_17, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_17_0
  · exact cases13_17_1
  · exact cases13_17_2
  · exact cases13_17_3
  · exact cases13_17_4
  · exact cases13_17_5
  · exact cases13_17_6
  · exact cases13_17_7
  · exact cases13_17_8
  · exact cases13_17_9
  · exact cases13_17_10
  · exact cases13_17_11
  · exact cases13_17_12

def cases13_18 : List (ℕ × ℕ × Bool) := [
  (630, 4, true)]

theorem cases13_18_0 : edgeOK1 13 630 true 4 0 = true := by decide +kernel
theorem cases13_18_1 : edgeOK1 13 630 true 4 1 = true := by decide +kernel
theorem cases13_18_2 : edgeOK1 13 630 true 4 2 = true := by decide +kernel
theorem cases13_18_3 : edgeOK1 13 630 true 4 3 = true := by decide +kernel
theorem cases13_18_4 : edgeOK1 13 630 true 4 4 = true := by decide +kernel
theorem cases13_18_5 : edgeOK1 13 630 true 4 5 = true := by decide +kernel
theorem cases13_18_6 : edgeOK1 13 630 true 4 6 = true := by decide +kernel
theorem cases13_18_7 : edgeOK1 13 630 true 4 7 = true := by decide +kernel
theorem cases13_18_8 : edgeOK1 13 630 true 4 8 = true := by decide +kernel
theorem cases13_18_9 : edgeOK1 13 630 true 4 9 = true := by decide +kernel
theorem cases13_18_10 : edgeOK1 13 630 true 4 10 = true := by decide +kernel
theorem cases13_18_11 : edgeOK1 13 630 true 4 11 = true := by decide +kernel
theorem cases13_18_12 : edgeOK1 13 630 true 4 12 = true := by decide +kernel

theorem cases13_18_ok : ∀ x ∈ cases13_18, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_18_0
  · exact cases13_18_1
  · exact cases13_18_2
  · exact cases13_18_3
  · exact cases13_18_4
  · exact cases13_18_5
  · exact cases13_18_6
  · exact cases13_18_7
  · exact cases13_18_8
  · exact cases13_18_9
  · exact cases13_18_10
  · exact cases13_18_11
  · exact cases13_18_12

def cases13_19 : List (ℕ × ℕ × Bool) := [
  (1260, 4, true)]

theorem cases13_19_0 : edgeOK1 13 1260 true 4 0 = true := by decide +kernel
theorem cases13_19_1 : edgeOK1 13 1260 true 4 1 = true := by decide +kernel
theorem cases13_19_2 : edgeOK1 13 1260 true 4 2 = true := by decide +kernel
theorem cases13_19_3 : edgeOK1 13 1260 true 4 3 = true := by decide +kernel
theorem cases13_19_4 : edgeOK1 13 1260 true 4 4 = true := by decide +kernel
theorem cases13_19_5 : edgeOK1 13 1260 true 4 5 = true := by decide +kernel
theorem cases13_19_6 : edgeOK1 13 1260 true 4 6 = true := by decide +kernel
theorem cases13_19_7 : edgeOK1 13 1260 true 4 7 = true := by decide +kernel
theorem cases13_19_8 : edgeOK1 13 1260 true 4 8 = true := by decide +kernel
theorem cases13_19_9 : edgeOK1 13 1260 true 4 9 = true := by decide +kernel
theorem cases13_19_10 : edgeOK1 13 1260 true 4 10 = true := by decide +kernel
theorem cases13_19_11 : edgeOK1 13 1260 true 4 11 = true := by decide +kernel
theorem cases13_19_12 : edgeOK1 13 1260 true 4 12 = true := by decide +kernel

theorem cases13_19_ok : ∀ x ∈ cases13_19, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases13_19_0
  · exact cases13_19_1
  · exact cases13_19_2
  · exact cases13_19_3
  · exact cases13_19_4
  · exact cases13_19_5
  · exact cases13_19_6
  · exact cases13_19_7
  · exact cases13_19_8
  · exact cases13_19_9
  · exact cases13_19_10
  · exact cases13_19_11
  · exact cases13_19_12

def cases13_20 : List (ℕ × ℕ × Bool) := [
  (406, 1, false), (407, 1, false), (409, 1, false), (411, 1, false), (413, 1, false), (414, 1,
  false), (415, 1, false), (417, 1, false), (419, 1, false), (421, 1, false), (630, 3, false)]

theorem cases13_20_ok : ∀ x ∈ cases13_20, edgeOK 13 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases13 : List (ℕ × ℕ × Bool) :=
  cases13_0 ++
  (cases13_1 ++
  (cases13_2 ++
  (cases13_3 ++
  (cases13_4 ++
  (cases13_5 ++
  (cases13_6 ++
  (cases13_7 ++
  (cases13_8 ++
  (cases13_9 ++
  (cases13_10 ++
  (cases13_11 ++
  (cases13_12 ++
  (cases13_13 ++
  (cases13_14 ++
  (cases13_15 ++
  (cases13_16 ++
  (cases13_17 ++
  (cases13_18 ++
  (cases13_19 ++
  (cases13_20))))))))))))))))))))

theorem cases13_ok : ∀ x ∈ cases13, edgeOK 13 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases13_0_ok,
  List.forall_mem_append.2 ⟨cases13_1_ok,
  List.forall_mem_append.2 ⟨cases13_2_ok,
  List.forall_mem_append.2 ⟨cases13_3_ok,
  List.forall_mem_append.2 ⟨cases13_4_ok,
  List.forall_mem_append.2 ⟨cases13_5_ok,
  List.forall_mem_append.2 ⟨cases13_6_ok,
  List.forall_mem_append.2 ⟨cases13_7_ok,
  List.forall_mem_append.2 ⟨cases13_8_ok,
  List.forall_mem_append.2 ⟨cases13_9_ok,
  List.forall_mem_append.2 ⟨cases13_10_ok,
  List.forall_mem_append.2 ⟨cases13_11_ok,
  List.forall_mem_append.2 ⟨cases13_12_ok,
  List.forall_mem_append.2 ⟨cases13_13_ok,
  List.forall_mem_append.2 ⟨cases13_14_ok,
  List.forall_mem_append.2 ⟨cases13_15_ok,
  List.forall_mem_append.2 ⟨cases13_16_ok,
  List.forall_mem_append.2 ⟨cases13_17_ok,
  List.forall_mem_append.2 ⟨cases13_18_ok,
  List.forall_mem_append.2 ⟨cases13_19_ok,
  cases13_20_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_13 : ∀ B < 13, killed 13 0 (B + 1) = true := by decide +kernel

theorem quadOK3_13_2 : quadOK3 cases13 13 2 = true := by decide +kernel
theorem quadOK3_13_3 : quadOK3 cases13 13 3 = true := by decide +kernel
theorem quadOK3_13_4 : quadOK3 cases13 13 4 = true := by decide +kernel
theorem quadOK3_13_5 : quadOK3 cases13 13 5 = true := by decide +kernel
theorem quadOK3_13_6 : quadOK3 cases13 13 6 = true := by decide +kernel
theorem quadOK3_13_7 : quadOK3 cases13 13 7 = true := by decide +kernel
theorem quadOK3_13_8 : quadOK3 cases13 13 8 = true := by decide +kernel
theorem quadOK3_13_9 : quadOK3 cases13 13 9 = true := by decide +kernel
theorem quadOK3_13_10 : quadOK3 cases13 13 10 = true := by decide +kernel
theorem quadOK3_13_11 : quadOK3 cases13 13 11 = true := by decide +kernel
theorem linOK3_13_1 : linOK3 cases13 13 1 = true := by decide +kernel
theorem linOK3_13_2 : linOK3 cases13 13 2 = true := by decide +kernel
theorem linOK3_13_3 : linOK3 cases13 13 3 = true := by decide +kernel
theorem linOK3_13_4 : linOK3 cases13 13 4 = true := by decide +kernel
theorem linOK3_13_5 : linOK3 cases13 13 5 = true := by decide +kernel
theorem linOK3_13_6 : linOK3 cases13 13 6 = true := by decide +kernel
theorem linOK3_13_7 : linOK3 cases13 13 7 = true := by decide +kernel
theorem linOK3_13_8 : linOK3 cases13 13 8 = true := by decide +kernel
theorem linOK3_13_9 : linOK3 cases13 13 9 = true := by decide +kernel
theorem linOK3_13_10 : linOK3 cases13 13 10 = true := by decide +kernel
theorem threeOK_13 : threeOK cases13 13 = true := by decide +kernel

theorem not_homomesic_len_13 {m : ℕ} (pat : Equiv.Perm (Fin 13)) (adj : Fin (13 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (13 - 1), i.1 + 3 < 13 → adj i = true) ∧
      adj ⟨13 - 3, by omega⟩ = false ∧ adj ⟨13 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (13 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 11) cases13 (by omega) (by omega) killed0_13 ?_ ?_
    threeOK_13 cases13_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_13_2
    · exact quadOK3_13_3
    · exact quadOK3_13_4
    · exact quadOK3_13_5
    · exact quadOK3_13_6
    · exact quadOK3_13_7
    · exact quadOK3_13_8
    · exact quadOK3_13_9
    · exact quadOK3_13_10
    · exact quadOK3_13_11
  · intro b h1 h2
    interval_cases b
    · exact linOK3_13_1
    · exact linOK3_13_2
    · exact linOK3_13_3
    · exact linOK3_13_4
    · exact linOK3_13_5
    · exact linOK3_13_6
    · exact linOK3_13_7
    · exact linOK3_13_8
    · exact linOK3_13_9
    · exact linOK3_13_10

end LehmerHomomesy
