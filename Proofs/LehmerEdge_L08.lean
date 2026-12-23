import Proofs.LehmerEdge_Length

/-!
Length 8: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases8_0 : List (ℕ × ℕ × Bool) := [
  (9, 6, true)]

theorem cases8_0_0 : edgeOK1 8 9 true 6 0 = true := by decide +kernel
theorem cases8_0_1 : edgeOK1 8 9 true 6 1 = true := by decide +kernel
theorem cases8_0_2 : edgeOK1 8 9 true 6 2 = true := by decide +kernel
theorem cases8_0_3 : edgeOK1 8 9 true 6 3 = true := by decide +kernel
theorem cases8_0_4 : edgeOK1 8 9 true 6 4 = true := by decide +kernel
theorem cases8_0_5 : edgeOK1 8 9 true 6 5 = true := by decide +kernel
theorem cases8_0_6 : edgeOK1 8 9 true 6 6 = true := by decide +kernel
theorem cases8_0_7 : edgeOK1 8 9 true 6 7 = true := by decide +kernel

theorem cases8_0_ok : ∀ x ∈ cases8_0, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_0_0
  · exact cases8_0_1
  · exact cases8_0_2
  · exact cases8_0_3
  · exact cases8_0_4
  · exact cases8_0_5
  · exact cases8_0_6
  · exact cases8_0_7

def cases8_1 : List (ℕ × ℕ × Bool) := [
  (15, 2, true)]

theorem cases8_1_0 : edgeOK1 8 15 true 2 0 = true := by decide +kernel
theorem cases8_1_1 : edgeOK1 8 15 true 2 1 = true := by decide +kernel
theorem cases8_1_2 : edgeOK1 8 15 true 2 2 = true := by decide +kernel
theorem cases8_1_3 : edgeOK1 8 15 true 2 3 = true := by decide +kernel
theorem cases8_1_4 : edgeOK1 8 15 true 2 4 = true := by decide +kernel
theorem cases8_1_5 : edgeOK1 8 15 true 2 5 = true := by decide +kernel
theorem cases8_1_6 : edgeOK1 8 15 true 2 6 = true := by decide +kernel
theorem cases8_1_7 : edgeOK1 8 15 true 2 7 = true := by decide +kernel

theorem cases8_1_ok : ∀ x ∈ cases8_1, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_1_0
  · exact cases8_1_1
  · exact cases8_1_2
  · exact cases8_1_3
  · exact cases8_1_4
  · exact cases8_1_5
  · exact cases8_1_6
  · exact cases8_1_7

def cases8_2 : List (ℕ × ℕ × Bool) := [
  (15, 4, true)]

theorem cases8_2_0 : edgeOK1 8 15 true 4 0 = true := by decide +kernel
theorem cases8_2_1 : edgeOK1 8 15 true 4 1 = true := by decide +kernel
theorem cases8_2_2 : edgeOK1 8 15 true 4 2 = true := by decide +kernel
theorem cases8_2_3 : edgeOK1 8 15 true 4 3 = true := by decide +kernel
theorem cases8_2_4 : edgeOK1 8 15 true 4 4 = true := by decide +kernel
theorem cases8_2_5 : edgeOK1 8 15 true 4 5 = true := by decide +kernel
theorem cases8_2_6 : edgeOK1 8 15 true 4 6 = true := by decide +kernel
theorem cases8_2_7 : edgeOK1 8 15 true 4 7 = true := by decide +kernel

theorem cases8_2_ok : ∀ x ∈ cases8_2, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_2_0
  · exact cases8_2_1
  · exact cases8_2_2
  · exact cases8_2_3
  · exact cases8_2_4
  · exact cases8_2_5
  · exact cases8_2_6
  · exact cases8_2_7

def cases8_3 : List (ℕ × ℕ × Bool) := [
  (15, 5, true)]

theorem cases8_3_0 : edgeOK1 8 15 true 5 0 = true := by decide +kernel
theorem cases8_3_1 : edgeOK1 8 15 true 5 1 = true := by decide +kernel
theorem cases8_3_2 : edgeOK1 8 15 true 5 2 = true := by decide +kernel
theorem cases8_3_3 : edgeOK1 8 15 true 5 3 = true := by decide +kernel
theorem cases8_3_4 : edgeOK1 8 15 true 5 4 = true := by decide +kernel
theorem cases8_3_5 : edgeOK1 8 15 true 5 5 = true := by decide +kernel
theorem cases8_3_6 : edgeOK1 8 15 true 5 6 = true := by decide +kernel
theorem cases8_3_7 : edgeOK1 8 15 true 5 7 = true := by decide +kernel

theorem cases8_3_ok : ∀ x ∈ cases8_3, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_3_0
  · exact cases8_3_1
  · exact cases8_3_2
  · exact cases8_3_3
  · exact cases8_3_4
  · exact cases8_3_5
  · exact cases8_3_6
  · exact cases8_3_7

def cases8_4 : List (ℕ × ℕ × Bool) := [
  (15, 6, true)]

theorem cases8_4_0 : edgeOK1 8 15 true 6 0 = true := by decide +kernel
theorem cases8_4_1 : edgeOK1 8 15 true 6 1 = true := by decide +kernel
theorem cases8_4_2 : edgeOK1 8 15 true 6 2 = true := by decide +kernel
theorem cases8_4_3 : edgeOK1 8 15 true 6 3 = true := by decide +kernel
theorem cases8_4_4 : edgeOK1 8 15 true 6 4 = true := by decide +kernel
theorem cases8_4_5 : edgeOK1 8 15 true 6 5 = true := by decide +kernel
theorem cases8_4_6 : edgeOK1 8 15 true 6 6 = true := by decide +kernel
theorem cases8_4_7 : edgeOK1 8 15 true 6 7 = true := by decide +kernel

theorem cases8_4_ok : ∀ x ∈ cases8_4, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_4_0
  · exact cases8_4_1
  · exact cases8_4_2
  · exact cases8_4_3
  · exact cases8_4_4
  · exact cases8_4_5
  · exact cases8_4_6
  · exact cases8_4_7

def cases8_5 : List (ℕ × ℕ × Bool) := [
  (9, 5, false), (10, 4, false), (10, 5, false), (10, 5, true), (10, 6, true), (13, 1, false),
  (14, 1, false), (15, 1, false), (15, 3, false), (15, 4, false), (15, 5, false), (21, 1,
  false), (23, 1, false)]

theorem cases8_5_ok : ∀ x ∈ cases8_5, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_6 : List (ℕ × ℕ × Bool) := [
  (25, 6, true)]

theorem cases8_6_0 : edgeOK1 8 25 true 6 0 = true := by decide +kernel
theorem cases8_6_1 : edgeOK1 8 25 true 6 1 = true := by decide +kernel
theorem cases8_6_2 : edgeOK1 8 25 true 6 2 = true := by decide +kernel
theorem cases8_6_3 : edgeOK1 8 25 true 6 3 = true := by decide +kernel
theorem cases8_6_4 : edgeOK1 8 25 true 6 4 = true := by decide +kernel
theorem cases8_6_5 : edgeOK1 8 25 true 6 5 = true := by decide +kernel
theorem cases8_6_6 : edgeOK1 8 25 true 6 6 = true := by decide +kernel
theorem cases8_6_7 : edgeOK1 8 25 true 6 7 = true := by decide +kernel

theorem cases8_6_ok : ∀ x ∈ cases8_6, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_6_0
  · exact cases8_6_1
  · exact cases8_6_2
  · exact cases8_6_3
  · exact cases8_6_4
  · exact cases8_6_5
  · exact cases8_6_6
  · exact cases8_6_7

def cases8_7 : List (ℕ × ℕ × Bool) := [
  (27, 4, true)]

theorem cases8_7_0 : edgeOK1 8 27 true 4 0 = true := by decide +kernel
theorem cases8_7_1 : edgeOK1 8 27 true 4 1 = true := by decide +kernel
theorem cases8_7_2 : edgeOK1 8 27 true 4 2 = true := by decide +kernel
theorem cases8_7_3 : edgeOK1 8 27 true 4 3 = true := by decide +kernel
theorem cases8_7_4 : edgeOK1 8 27 true 4 4 = true := by decide +kernel
theorem cases8_7_5 : edgeOK1 8 27 true 4 5 = true := by decide +kernel
theorem cases8_7_6 : edgeOK1 8 27 true 4 6 = true := by decide +kernel
theorem cases8_7_7 : edgeOK1 8 27 true 4 7 = true := by decide +kernel

theorem cases8_7_ok : ∀ x ∈ cases8_7, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_7_0
  · exact cases8_7_1
  · exact cases8_7_2
  · exact cases8_7_3
  · exact cases8_7_4
  · exact cases8_7_5
  · exact cases8_7_6
  · exact cases8_7_7

def cases8_8 : List (ℕ × ℕ × Bool) := [
  (27, 6, true)]

theorem cases8_8_0 : edgeOK1 8 27 true 6 0 = true := by decide +kernel
theorem cases8_8_1 : edgeOK1 8 27 true 6 1 = true := by decide +kernel
theorem cases8_8_2 : edgeOK1 8 27 true 6 2 = true := by decide +kernel
theorem cases8_8_3 : edgeOK1 8 27 true 6 3 = true := by decide +kernel
theorem cases8_8_4 : edgeOK1 8 27 true 6 4 = true := by decide +kernel
theorem cases8_8_5 : edgeOK1 8 27 true 6 5 = true := by decide +kernel
theorem cases8_8_6 : edgeOK1 8 27 true 6 6 = true := by decide +kernel
theorem cases8_8_7 : edgeOK1 8 27 true 6 7 = true := by decide +kernel

theorem cases8_8_ok : ∀ x ∈ cases8_8, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_8_0
  · exact cases8_8_1
  · exact cases8_8_2
  · exact cases8_8_3
  · exact cases8_8_4
  · exact cases8_8_5
  · exact cases8_8_6
  · exact cases8_8_7

def cases8_9 : List (ℕ × ℕ × Bool) := [
  (25, 1, false), (25, 5, false), (25, 6, false), (27, 1, false), (27, 3, false), (27, 4,
  false), (27, 6, false), (29, 1, false), (30, 1, false), (30, 2, false), (30, 2, true), (30, 3,
  false), (30, 3, true), (30, 4, false)]

theorem cases8_9_ok : ∀ x ∈ cases8_9, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_10 : List (ℕ × ℕ × Bool) := [
  (30, 4, true), (30, 5, false), (30, 5, true), (30, 6, false), (30, 6, true), (31, 1, false),
  (33, 1, false), (35, 1, false), (37, 1, false), (38, 1, false), (39, 1, false), (41, 1,
  false), (43, 1, false)]

theorem cases8_10_ok : ∀ x ∈ cases8_10, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_11 : List (ℕ × ℕ × Bool) := [
  (45, 2, true)]

theorem cases8_11_0 : edgeOK1 8 45 true 2 0 = true := by decide +kernel
theorem cases8_11_1 : edgeOK1 8 45 true 2 1 = true := by decide +kernel
theorem cases8_11_2 : edgeOK1 8 45 true 2 2 = true := by decide +kernel
theorem cases8_11_3 : edgeOK1 8 45 true 2 3 = true := by decide +kernel
theorem cases8_11_4 : edgeOK1 8 45 true 2 4 = true := by decide +kernel
theorem cases8_11_5 : edgeOK1 8 45 true 2 5 = true := by decide +kernel
theorem cases8_11_6 : edgeOK1 8 45 true 2 6 = true := by decide +kernel
theorem cases8_11_7 : edgeOK1 8 45 true 2 7 = true := by decide +kernel

theorem cases8_11_ok : ∀ x ∈ cases8_11, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_11_0
  · exact cases8_11_1
  · exact cases8_11_2
  · exact cases8_11_3
  · exact cases8_11_4
  · exact cases8_11_5
  · exact cases8_11_6
  · exact cases8_11_7

def cases8_12 : List (ℕ × ℕ × Bool) := [
  (45, 3, true)]

theorem cases8_12_0 : edgeOK1 8 45 true 3 0 = true := by decide +kernel
theorem cases8_12_1 : edgeOK1 8 45 true 3 1 = true := by decide +kernel
theorem cases8_12_2 : edgeOK1 8 45 true 3 2 = true := by decide +kernel
theorem cases8_12_3 : edgeOK1 8 45 true 3 3 = true := by decide +kernel
theorem cases8_12_4 : edgeOK1 8 45 true 3 4 = true := by decide +kernel
theorem cases8_12_5 : edgeOK1 8 45 true 3 5 = true := by decide +kernel
theorem cases8_12_6 : edgeOK1 8 45 true 3 6 = true := by decide +kernel
theorem cases8_12_7 : edgeOK1 8 45 true 3 7 = true := by decide +kernel

theorem cases8_12_ok : ∀ x ∈ cases8_12, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_12_0
  · exact cases8_12_1
  · exact cases8_12_2
  · exact cases8_12_3
  · exact cases8_12_4
  · exact cases8_12_5
  · exact cases8_12_6
  · exact cases8_12_7

def cases8_13 : List (ℕ × ℕ × Bool) := [
  (45, 4, true)]

theorem cases8_13_0 : edgeOK1 8 45 true 4 0 = true := by decide +kernel
theorem cases8_13_1 : edgeOK1 8 45 true 4 1 = true := by decide +kernel
theorem cases8_13_2 : edgeOK1 8 45 true 4 2 = true := by decide +kernel
theorem cases8_13_3 : edgeOK1 8 45 true 4 3 = true := by decide +kernel
theorem cases8_13_4 : edgeOK1 8 45 true 4 4 = true := by decide +kernel
theorem cases8_13_5 : edgeOK1 8 45 true 4 5 = true := by decide +kernel
theorem cases8_13_6 : edgeOK1 8 45 true 4 6 = true := by decide +kernel
theorem cases8_13_7 : edgeOK1 8 45 true 4 7 = true := by decide +kernel

theorem cases8_13_ok : ∀ x ∈ cases8_13, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_13_0
  · exact cases8_13_1
  · exact cases8_13_2
  · exact cases8_13_3
  · exact cases8_13_4
  · exact cases8_13_5
  · exact cases8_13_6
  · exact cases8_13_7

def cases8_14 : List (ℕ × ℕ × Bool) := [
  (45, 5, true)]

theorem cases8_14_0 : edgeOK1 8 45 true 5 0 = true := by decide +kernel
theorem cases8_14_1 : edgeOK1 8 45 true 5 1 = true := by decide +kernel
theorem cases8_14_2 : edgeOK1 8 45 true 5 2 = true := by decide +kernel
theorem cases8_14_3 : edgeOK1 8 45 true 5 3 = true := by decide +kernel
theorem cases8_14_4 : edgeOK1 8 45 true 5 4 = true := by decide +kernel
theorem cases8_14_5 : edgeOK1 8 45 true 5 5 = true := by decide +kernel
theorem cases8_14_6 : edgeOK1 8 45 true 5 6 = true := by decide +kernel
theorem cases8_14_7 : edgeOK1 8 45 true 5 7 = true := by decide +kernel

theorem cases8_14_ok : ∀ x ∈ cases8_14, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_14_0
  · exact cases8_14_1
  · exact cases8_14_2
  · exact cases8_14_3
  · exact cases8_14_4
  · exact cases8_14_5
  · exact cases8_14_6
  · exact cases8_14_7

def cases8_15 : List (ℕ × ℕ × Bool) := [
  (45, 6, true)]

theorem cases8_15_0 : edgeOK1 8 45 true 6 0 = true := by decide +kernel
theorem cases8_15_1 : edgeOK1 8 45 true 6 1 = true := by decide +kernel
theorem cases8_15_2 : edgeOK1 8 45 true 6 2 = true := by decide +kernel
theorem cases8_15_3 : edgeOK1 8 45 true 6 3 = true := by decide +kernel
theorem cases8_15_4 : edgeOK1 8 45 true 6 4 = true := by decide +kernel
theorem cases8_15_5 : edgeOK1 8 45 true 6 5 = true := by decide +kernel
theorem cases8_15_6 : edgeOK1 8 45 true 6 6 = true := by decide +kernel
theorem cases8_15_7 : edgeOK1 8 45 true 6 7 = true := by decide +kernel

theorem cases8_15_ok : ∀ x ∈ cases8_15, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_15_0
  · exact cases8_15_1
  · exact cases8_15_2
  · exact cases8_15_3
  · exact cases8_15_4
  · exact cases8_15_5
  · exact cases8_15_6
  · exact cases8_15_7

def cases8_16 : List (ℕ × ℕ × Bool) := [
  (45, 1, false), (45, 2, false), (45, 3, false), (45, 4, false), (45, 5, false), (46, 1,
  false), (47, 1, false), (49, 1, false), (50, 5, false), (50, 5, true), (50, 6, true), (51, 1,
  false)]

theorem cases8_16_ok : ∀ x ∈ cases8_16, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_17 : List (ℕ × ℕ × Bool) := [
  (53, 1, false), (54, 1, false), (54, 6, true), (55, 1, false), (57, 1, false), (58, 1, false),
  (59, 1, false), (60, 4, true), (60, 5, true), (61, 1, false), (62, 1, false), (63, 1, false),
  (65, 1, false), (66, 1, false)]

theorem cases8_17_ok : ∀ x ∈ cases8_17, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_18 : List (ℕ × ℕ × Bool) := [
  (75, 6, true)]

theorem cases8_18_0 : edgeOK1 8 75 true 6 0 = true := by decide +kernel
theorem cases8_18_1 : edgeOK1 8 75 true 6 1 = true := by decide +kernel
theorem cases8_18_2 : edgeOK1 8 75 true 6 2 = true := by decide +kernel
theorem cases8_18_3 : edgeOK1 8 75 true 6 3 = true := by decide +kernel
theorem cases8_18_4 : edgeOK1 8 75 true 6 4 = true := by decide +kernel
theorem cases8_18_5 : edgeOK1 8 75 true 6 5 = true := by decide +kernel
theorem cases8_18_6 : edgeOK1 8 75 true 6 6 = true := by decide +kernel
theorem cases8_18_7 : edgeOK1 8 75 true 6 7 = true := by decide +kernel

theorem cases8_18_ok : ∀ x ∈ cases8_18, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_18_0
  · exact cases8_18_1
  · exact cases8_18_2
  · exact cases8_18_3
  · exact cases8_18_4
  · exact cases8_18_5
  · exact cases8_18_6
  · exact cases8_18_7

def cases8_19 : List (ℕ × ℕ × Bool) := [
  (67, 1, false), (69, 1, false), (70, 1, false), (71, 1, false), (73, 1, false), (74, 1,
  false), (75, 1, false), (75, 6, false), (77, 1, false), (78, 1, false), (79, 1, false), (81,
  1, false), (82, 1, false), (83, 1, false)]

theorem cases8_19_ok : ∀ x ∈ cases8_19, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_20 : List (ℕ × ℕ × Bool) := [
  (85, 1, false), (86, 1, false), (87, 1, false), (89, 1, false), (90, 1, false), (90, 2, true),
  (91, 1, false), (93, 1, false), (94, 1, false), (95, 1, false), (97, 1, false), (98, 1,
  false), (99, 1, false), (101, 1, false), (102, 1, false)]

theorem cases8_20_ok : ∀ x ∈ cases8_20, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_21 : List (ℕ × ℕ × Bool) := [
  (103, 1, false), (105, 1, false), (106, 1, false), (107, 1, false), (108, 4, true), (109, 1,
  false), (110, 1, false), (111, 1, false), (113, 1, false), (114, 1, false), (115, 1, false),
  (117, 1, false), (118, 1, false), (119, 1, false), (120, 1, false)]

theorem cases8_21_ok : ∀ x ∈ cases8_21, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_22 : List (ℕ × ℕ × Bool) := [
  (135, 3, true)]

theorem cases8_22_0 : edgeOK1 8 135 true 3 0 = true := by decide +kernel
theorem cases8_22_1 : edgeOK1 8 135 true 3 1 = true := by decide +kernel
theorem cases8_22_2 : edgeOK1 8 135 true 3 2 = true := by decide +kernel
theorem cases8_22_3 : edgeOK1 8 135 true 3 3 = true := by decide +kernel
theorem cases8_22_4 : edgeOK1 8 135 true 3 4 = true := by decide +kernel
theorem cases8_22_5 : edgeOK1 8 135 true 3 5 = true := by decide +kernel
theorem cases8_22_6 : edgeOK1 8 135 true 3 6 = true := by decide +kernel
theorem cases8_22_7 : edgeOK1 8 135 true 3 7 = true := by decide +kernel

theorem cases8_22_ok : ∀ x ∈ cases8_22, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_22_0
  · exact cases8_22_1
  · exact cases8_22_2
  · exact cases8_22_3
  · exact cases8_22_4
  · exact cases8_22_5
  · exact cases8_22_6
  · exact cases8_22_7

def cases8_23 : List (ℕ × ℕ × Bool) := [
  (135, 4, true)]

theorem cases8_23_0 : edgeOK1 8 135 true 4 0 = true := by decide +kernel
theorem cases8_23_1 : edgeOK1 8 135 true 4 1 = true := by decide +kernel
theorem cases8_23_2 : edgeOK1 8 135 true 4 2 = true := by decide +kernel
theorem cases8_23_3 : edgeOK1 8 135 true 4 3 = true := by decide +kernel
theorem cases8_23_4 : edgeOK1 8 135 true 4 4 = true := by decide +kernel
theorem cases8_23_5 : edgeOK1 8 135 true 4 5 = true := by decide +kernel
theorem cases8_23_6 : edgeOK1 8 135 true 4 6 = true := by decide +kernel
theorem cases8_23_7 : edgeOK1 8 135 true 4 7 = true := by decide +kernel

theorem cases8_23_ok : ∀ x ∈ cases8_23, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_23_0
  · exact cases8_23_1
  · exact cases8_23_2
  · exact cases8_23_3
  · exact cases8_23_4
  · exact cases8_23_5
  · exact cases8_23_6
  · exact cases8_23_7

def cases8_24 : List (ℕ × ℕ × Bool) := [
  (135, 6, true)]

theorem cases8_24_0 : edgeOK1 8 135 true 6 0 = true := by decide +kernel
theorem cases8_24_1 : edgeOK1 8 135 true 6 1 = true := by decide +kernel
theorem cases8_24_2 : edgeOK1 8 135 true 6 2 = true := by decide +kernel
theorem cases8_24_3 : edgeOK1 8 135 true 6 3 = true := by decide +kernel
theorem cases8_24_4 : edgeOK1 8 135 true 6 4 = true := by decide +kernel
theorem cases8_24_5 : edgeOK1 8 135 true 6 5 = true := by decide +kernel
theorem cases8_24_6 : edgeOK1 8 135 true 6 6 = true := by decide +kernel
theorem cases8_24_7 : edgeOK1 8 135 true 6 7 = true := by decide +kernel

theorem cases8_24_ok : ∀ x ∈ cases8_24, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases8_24_0
  · exact cases8_24_1
  · exact cases8_24_2
  · exact cases8_24_3
  · exact cases8_24_4
  · exact cases8_24_5
  · exact cases8_24_6
  · exact cases8_24_7

def cases8_25 : List (ℕ × ℕ × Bool) := [
  (121, 1, false), (122, 1, false), (123, 1, false), (124, 1, false), (125, 1, false), (126, 1,
  false), (127, 1, false), (128, 1, false), (129, 1, false), (130, 1, false), (131, 1, false),
  (132, 1, false), (133, 1, false), (134, 1, false), (135, 1, false), (135, 3, false), (136, 1,
  false), (137, 1, false), (138, 1, false)]

theorem cases8_25_ok : ∀ x ∈ cases8_25, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_26 : List (ℕ × ℕ × Bool) := [
  (139, 1, false), (140, 1, false), (141, 1, false), (142, 1, false), (143, 1, false), (144, 1,
  false), (145, 1, false), (146, 1, false), (147, 1, false), (148, 1, false), (149, 1, false),
  (150, 1, false), (151, 1, false), (152, 1, false), (153, 1, false), (154, 1, false), (155, 1,
  false), (156, 1, false), (157, 1, false), (158, 1, false)]

theorem cases8_26_ok : ∀ x ∈ cases8_26, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_27 : List (ℕ × ℕ × Bool) := [
  (159, 1, false), (160, 1, false), (161, 1, false), (162, 1, false), (163, 1, false), (164, 1,
  false), (165, 1, false), (166, 1, false), (167, 1, false), (168, 1, false), (169, 1, false),
  (170, 1, false), (171, 1, false), (172, 1, false), (173, 1, false), (174, 1, false), (175, 1,
  false), (176, 1, false), (177, 1, false), (178, 1, false)]

theorem cases8_27_ok : ∀ x ∈ cases8_27, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8_28 : List (ℕ × ℕ × Bool) := [
  (179, 1, false), (180, 1, false), (180, 4, true), (181, 1, false), (270, 3, false), (270, 3,
  true), (270, 4, true), (540, 4, true)]

theorem cases8_28_ok : ∀ x ∈ cases8_28, edgeOK 8 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases8 : List (ℕ × ℕ × Bool) :=
  cases8_0 ++
  (cases8_1 ++
  (cases8_2 ++
  (cases8_3 ++
  (cases8_4 ++
  (cases8_5 ++
  (cases8_6 ++
  (cases8_7 ++
  (cases8_8 ++
  (cases8_9 ++
  (cases8_10 ++
  (cases8_11 ++
  (cases8_12 ++
  (cases8_13 ++
  (cases8_14 ++
  (cases8_15 ++
  (cases8_16 ++
  (cases8_17 ++
  (cases8_18 ++
  (cases8_19 ++
  (cases8_20 ++
  (cases8_21 ++
  (cases8_22 ++
  (cases8_23 ++
  (cases8_24 ++
  (cases8_25 ++
  (cases8_26 ++
  (cases8_27 ++
  (cases8_28))))))))))))))))))))))))))))

theorem cases8_ok : ∀ x ∈ cases8, edgeOK 8 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases8_0_ok,
  List.forall_mem_append.2 ⟨cases8_1_ok,
  List.forall_mem_append.2 ⟨cases8_2_ok,
  List.forall_mem_append.2 ⟨cases8_3_ok,
  List.forall_mem_append.2 ⟨cases8_4_ok,
  List.forall_mem_append.2 ⟨cases8_5_ok,
  List.forall_mem_append.2 ⟨cases8_6_ok,
  List.forall_mem_append.2 ⟨cases8_7_ok,
  List.forall_mem_append.2 ⟨cases8_8_ok,
  List.forall_mem_append.2 ⟨cases8_9_ok,
  List.forall_mem_append.2 ⟨cases8_10_ok,
  List.forall_mem_append.2 ⟨cases8_11_ok,
  List.forall_mem_append.2 ⟨cases8_12_ok,
  List.forall_mem_append.2 ⟨cases8_13_ok,
  List.forall_mem_append.2 ⟨cases8_14_ok,
  List.forall_mem_append.2 ⟨cases8_15_ok,
  List.forall_mem_append.2 ⟨cases8_16_ok,
  List.forall_mem_append.2 ⟨cases8_17_ok,
  List.forall_mem_append.2 ⟨cases8_18_ok,
  List.forall_mem_append.2 ⟨cases8_19_ok,
  List.forall_mem_append.2 ⟨cases8_20_ok,
  List.forall_mem_append.2 ⟨cases8_21_ok,
  List.forall_mem_append.2 ⟨cases8_22_ok,
  List.forall_mem_append.2 ⟨cases8_23_ok,
  List.forall_mem_append.2 ⟨cases8_24_ok,
  List.forall_mem_append.2 ⟨cases8_25_ok,
  List.forall_mem_append.2 ⟨cases8_26_ok,
  List.forall_mem_append.2 ⟨cases8_27_ok,
  cases8_28_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_8 : ∀ B < 8, killed 8 0 (B + 1) = true := by decide +kernel

theorem quadOK3_8_2 : quadOK3 cases8 8 2 = true := by decide +kernel
theorem quadOK3_8_3 : quadOK3 cases8 8 3 = true := by decide +kernel
theorem quadOK3_8_4 : quadOK3 cases8 8 4 = true := by decide +kernel
theorem quadOK3_8_5 : quadOK3 cases8 8 5 = true := by decide +kernel
theorem quadOK3_8_6 : quadOK3 cases8 8 6 = true := by decide +kernel
theorem linOK3_8_1 : linOK3 cases8 8 1 = true := by decide +kernel
theorem linOK3_8_2 : linOK3 cases8 8 2 = true := by decide +kernel
theorem linOK3_8_3 : linOK3 cases8 8 3 = true := by decide +kernel
theorem linOK3_8_4 : linOK3 cases8 8 4 = true := by decide +kernel
theorem linOK3_8_5 : linOK3 cases8 8 5 = true := by decide +kernel
theorem threeOK_8 : threeOK cases8 8 = true := by decide +kernel

theorem not_homomesic_len_8 {m : ℕ} (pat : Equiv.Perm (Fin 8)) (adj : Fin (8 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (8 - 1), i.1 + 3 < 8 → adj i = true) ∧
      adj ⟨8 - 3, by omega⟩ = false ∧ adj ⟨8 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (8 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 6) cases8 (by omega) (by omega) killed0_8 ?_ ?_
    threeOK_8 cases8_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_8_2
    · exact quadOK3_8_3
    · exact quadOK3_8_4
    · exact quadOK3_8_5
    · exact quadOK3_8_6
  · intro b h1 h2
    interval_cases b
    · exact linOK3_8_1
    · exact linOK3_8_2
    · exact linOK3_8_3
    · exact linOK3_8_4
    · exact linOK3_8_5

end LehmerHomomesy
