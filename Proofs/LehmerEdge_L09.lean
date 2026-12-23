import Proofs.LehmerEdge_Length

/-!
Length 9: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases9_0 : List (ℕ × ℕ × Bool) := [
  (28, 7, true)]

theorem cases9_0_0 : edgeOK1 9 28 true 7 0 = true := by decide +kernel
theorem cases9_0_1 : edgeOK1 9 28 true 7 1 = true := by decide +kernel
theorem cases9_0_2 : edgeOK1 9 28 true 7 2 = true := by decide +kernel
theorem cases9_0_3 : edgeOK1 9 28 true 7 3 = true := by decide +kernel
theorem cases9_0_4 : edgeOK1 9 28 true 7 4 = true := by decide +kernel
theorem cases9_0_5 : edgeOK1 9 28 true 7 5 = true := by decide +kernel
theorem cases9_0_6 : edgeOK1 9 28 true 7 6 = true := by decide +kernel
theorem cases9_0_7 : edgeOK1 9 28 true 7 7 = true := by decide +kernel
theorem cases9_0_8 : edgeOK1 9 28 true 7 8 = true := by decide +kernel

theorem cases9_0_ok : ∀ x ∈ cases9_0, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_0_0
  · exact cases9_0_1
  · exact cases9_0_2
  · exact cases9_0_3
  · exact cases9_0_4
  · exact cases9_0_5
  · exact cases9_0_6
  · exact cases9_0_7
  · exact cases9_0_8

def cases9_1 : List (ℕ × ℕ × Bool) := [
  (30, 6, true)]

theorem cases9_1_0 : edgeOK1 9 30 true 6 0 = true := by decide +kernel
theorem cases9_1_1 : edgeOK1 9 30 true 6 1 = true := by decide +kernel
theorem cases9_1_2 : edgeOK1 9 30 true 6 2 = true := by decide +kernel
theorem cases9_1_3 : edgeOK1 9 30 true 6 3 = true := by decide +kernel
theorem cases9_1_4 : edgeOK1 9 30 true 6 4 = true := by decide +kernel
theorem cases9_1_5 : edgeOK1 9 30 true 6 5 = true := by decide +kernel
theorem cases9_1_6 : edgeOK1 9 30 true 6 6 = true := by decide +kernel
theorem cases9_1_7 : edgeOK1 9 30 true 6 7 = true := by decide +kernel
theorem cases9_1_8 : edgeOK1 9 30 true 6 8 = true := by decide +kernel

theorem cases9_1_ok : ∀ x ∈ cases9_1, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_1_0
  · exact cases9_1_1
  · exact cases9_1_2
  · exact cases9_1_3
  · exact cases9_1_4
  · exact cases9_1_5
  · exact cases9_1_6
  · exact cases9_1_7
  · exact cases9_1_8

def cases9_2 : List (ℕ × ℕ × Bool) := [
  (30, 7, true)]

theorem cases9_2_0 : edgeOK1 9 30 true 7 0 = true := by decide +kernel
theorem cases9_2_1 : edgeOK1 9 30 true 7 1 = true := by decide +kernel
theorem cases9_2_2 : edgeOK1 9 30 true 7 2 = true := by decide +kernel
theorem cases9_2_3 : edgeOK1 9 30 true 7 3 = true := by decide +kernel
theorem cases9_2_4 : edgeOK1 9 30 true 7 4 = true := by decide +kernel
theorem cases9_2_5 : edgeOK1 9 30 true 7 5 = true := by decide +kernel
theorem cases9_2_6 : edgeOK1 9 30 true 7 6 = true := by decide +kernel
theorem cases9_2_7 : edgeOK1 9 30 true 7 7 = true := by decide +kernel
theorem cases9_2_8 : edgeOK1 9 30 true 7 8 = true := by decide +kernel

theorem cases9_2_ok : ∀ x ∈ cases9_2, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_2_0
  · exact cases9_2_1
  · exact cases9_2_2
  · exact cases9_2_3
  · exact cases9_2_4
  · exact cases9_2_5
  · exact cases9_2_6
  · exact cases9_2_7
  · exact cases9_2_8

def cases9_3 : List (ℕ × ℕ × Bool) := [
  (44, 3, true)]

theorem cases9_3_0 : edgeOK1 9 44 true 3 0 = true := by decide +kernel
theorem cases9_3_1 : edgeOK1 9 44 true 3 1 = true := by decide +kernel
theorem cases9_3_2 : edgeOK1 9 44 true 3 2 = true := by decide +kernel
theorem cases9_3_3 : edgeOK1 9 44 true 3 3 = true := by decide +kernel
theorem cases9_3_4 : edgeOK1 9 44 true 3 4 = true := by decide +kernel
theorem cases9_3_5 : edgeOK1 9 44 true 3 5 = true := by decide +kernel
theorem cases9_3_6 : edgeOK1 9 44 true 3 6 = true := by decide +kernel
theorem cases9_3_7 : edgeOK1 9 44 true 3 7 = true := by decide +kernel
theorem cases9_3_8 : edgeOK1 9 44 true 3 8 = true := by decide +kernel

theorem cases9_3_ok : ∀ x ∈ cases9_3, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_3_0
  · exact cases9_3_1
  · exact cases9_3_2
  · exact cases9_3_3
  · exact cases9_3_4
  · exact cases9_3_5
  · exact cases9_3_6
  · exact cases9_3_7
  · exact cases9_3_8

def cases9_4 : List (ℕ × ℕ × Bool) := [
  (44, 4, true)]

theorem cases9_4_0 : edgeOK1 9 44 true 4 0 = true := by decide +kernel
theorem cases9_4_1 : edgeOK1 9 44 true 4 1 = true := by decide +kernel
theorem cases9_4_2 : edgeOK1 9 44 true 4 2 = true := by decide +kernel
theorem cases9_4_3 : edgeOK1 9 44 true 4 3 = true := by decide +kernel
theorem cases9_4_4 : edgeOK1 9 44 true 4 4 = true := by decide +kernel
theorem cases9_4_5 : edgeOK1 9 44 true 4 5 = true := by decide +kernel
theorem cases9_4_6 : edgeOK1 9 44 true 4 6 = true := by decide +kernel
theorem cases9_4_7 : edgeOK1 9 44 true 4 7 = true := by decide +kernel
theorem cases9_4_8 : edgeOK1 9 44 true 4 8 = true := by decide +kernel

theorem cases9_4_ok : ∀ x ∈ cases9_4, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_4_0
  · exact cases9_4_1
  · exact cases9_4_2
  · exact cases9_4_3
  · exact cases9_4_4
  · exact cases9_4_5
  · exact cases9_4_6
  · exact cases9_4_7
  · exact cases9_4_8

def cases9_5 : List (ℕ × ℕ × Bool) := [
  (50, 5, true)]

theorem cases9_5_0 : edgeOK1 9 50 true 5 0 = true := by decide +kernel
theorem cases9_5_1 : edgeOK1 9 50 true 5 1 = true := by decide +kernel
theorem cases9_5_2 : edgeOK1 9 50 true 5 2 = true := by decide +kernel
theorem cases9_5_3 : edgeOK1 9 50 true 5 3 = true := by decide +kernel
theorem cases9_5_4 : edgeOK1 9 50 true 5 4 = true := by decide +kernel
theorem cases9_5_5 : edgeOK1 9 50 true 5 5 = true := by decide +kernel
theorem cases9_5_6 : edgeOK1 9 50 true 5 6 = true := by decide +kernel
theorem cases9_5_7 : edgeOK1 9 50 true 5 7 = true := by decide +kernel
theorem cases9_5_8 : edgeOK1 9 50 true 5 8 = true := by decide +kernel

theorem cases9_5_ok : ∀ x ∈ cases9_5, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_5_0
  · exact cases9_5_1
  · exact cases9_5_2
  · exact cases9_5_3
  · exact cases9_5_4
  · exact cases9_5_5
  · exact cases9_5_6
  · exact cases9_5_7
  · exact cases9_5_8

def cases9_6 : List (ℕ × ℕ × Bool) := [
  (50, 6, true)]

theorem cases9_6_0 : edgeOK1 9 50 true 6 0 = true := by decide +kernel
theorem cases9_6_1 : edgeOK1 9 50 true 6 1 = true := by decide +kernel
theorem cases9_6_2 : edgeOK1 9 50 true 6 2 = true := by decide +kernel
theorem cases9_6_3 : edgeOK1 9 50 true 6 3 = true := by decide +kernel
theorem cases9_6_4 : edgeOK1 9 50 true 6 4 = true := by decide +kernel
theorem cases9_6_5 : edgeOK1 9 50 true 6 5 = true := by decide +kernel
theorem cases9_6_6 : edgeOK1 9 50 true 6 6 = true := by decide +kernel
theorem cases9_6_7 : edgeOK1 9 50 true 6 7 = true := by decide +kernel
theorem cases9_6_8 : edgeOK1 9 50 true 6 8 = true := by decide +kernel

theorem cases9_6_ok : ∀ x ∈ cases9_6, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_6_0
  · exact cases9_6_1
  · exact cases9_6_2
  · exact cases9_6_3
  · exact cases9_6_4
  · exact cases9_6_5
  · exact cases9_6_6
  · exact cases9_6_7
  · exact cases9_6_8

def cases9_7 : List (ℕ × ℕ × Bool) := [
  (11, 5, false), (11, 6, true), (25, 1, false), (25, 5, false), (25, 6, false), (25, 6, true),
  (30, 4, false), (30, 6, false), (33, 1, false), (33, 6, true), (35, 1, false), (43, 1, false),
  (44, 4, false), (50, 5, false), (51, 1, false), (53, 1, false), (55, 3, false)]

theorem cases9_7_ok : ∀ x ∈ cases9_7, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_8 : List (ℕ × ℕ × Bool) := [
  (60, 4, true)]

theorem cases9_8_0 : edgeOK1 9 60 true 4 0 = true := by decide +kernel
theorem cases9_8_1 : edgeOK1 9 60 true 4 1 = true := by decide +kernel
theorem cases9_8_2 : edgeOK1 9 60 true 4 2 = true := by decide +kernel
theorem cases9_8_3 : edgeOK1 9 60 true 4 3 = true := by decide +kernel
theorem cases9_8_4 : edgeOK1 9 60 true 4 4 = true := by decide +kernel
theorem cases9_8_5 : edgeOK1 9 60 true 4 5 = true := by decide +kernel
theorem cases9_8_6 : edgeOK1 9 60 true 4 6 = true := by decide +kernel
theorem cases9_8_7 : edgeOK1 9 60 true 4 7 = true := by decide +kernel
theorem cases9_8_8 : edgeOK1 9 60 true 4 8 = true := by decide +kernel

theorem cases9_8_ok : ∀ x ∈ cases9_8, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_8_0
  · exact cases9_8_1
  · exact cases9_8_2
  · exact cases9_8_3
  · exact cases9_8_4
  · exact cases9_8_5
  · exact cases9_8_6
  · exact cases9_8_7
  · exact cases9_8_8

def cases9_9 : List (ℕ × ℕ × Bool) := [
  (60, 6, true)]

theorem cases9_9_0 : edgeOK1 9 60 true 6 0 = true := by decide +kernel
theorem cases9_9_1 : edgeOK1 9 60 true 6 1 = true := by decide +kernel
theorem cases9_9_2 : edgeOK1 9 60 true 6 2 = true := by decide +kernel
theorem cases9_9_3 : edgeOK1 9 60 true 6 3 = true := by decide +kernel
theorem cases9_9_4 : edgeOK1 9 60 true 6 4 = true := by decide +kernel
theorem cases9_9_5 : edgeOK1 9 60 true 6 5 = true := by decide +kernel
theorem cases9_9_6 : edgeOK1 9 60 true 6 6 = true := by decide +kernel
theorem cases9_9_7 : edgeOK1 9 60 true 6 7 = true := by decide +kernel
theorem cases9_9_8 : edgeOK1 9 60 true 6 8 = true := by decide +kernel

theorem cases9_9_ok : ∀ x ∈ cases9_9, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_9_0
  · exact cases9_9_1
  · exact cases9_9_2
  · exact cases9_9_3
  · exact cases9_9_4
  · exact cases9_9_5
  · exact cases9_9_6
  · exact cases9_9_7
  · exact cases9_9_8

def cases9_10 : List (ℕ × ℕ × Bool) := [
  (60, 7, true)]

theorem cases9_10_0 : edgeOK1 9 60 true 7 0 = true := by decide +kernel
theorem cases9_10_1 : edgeOK1 9 60 true 7 1 = true := by decide +kernel
theorem cases9_10_2 : edgeOK1 9 60 true 7 2 = true := by decide +kernel
theorem cases9_10_3 : edgeOK1 9 60 true 7 3 = true := by decide +kernel
theorem cases9_10_4 : edgeOK1 9 60 true 7 4 = true := by decide +kernel
theorem cases9_10_5 : edgeOK1 9 60 true 7 5 = true := by decide +kernel
theorem cases9_10_6 : edgeOK1 9 60 true 7 6 = true := by decide +kernel
theorem cases9_10_7 : edgeOK1 9 60 true 7 7 = true := by decide +kernel
theorem cases9_10_8 : edgeOK1 9 60 true 7 8 = true := by decide +kernel

theorem cases9_10_ok : ∀ x ∈ cases9_10, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_10_0
  · exact cases9_10_1
  · exact cases9_10_2
  · exact cases9_10_3
  · exact cases9_10_4
  · exact cases9_10_5
  · exact cases9_10_6
  · exact cases9_10_7
  · exact cases9_10_8

def cases9_11 : List (ℕ × ℕ × Bool) := [
  (66, 6, true)]

theorem cases9_11_0 : edgeOK1 9 66 true 6 0 = true := by decide +kernel
theorem cases9_11_1 : edgeOK1 9 66 true 6 1 = true := by decide +kernel
theorem cases9_11_2 : edgeOK1 9 66 true 6 2 = true := by decide +kernel
theorem cases9_11_3 : edgeOK1 9 66 true 6 3 = true := by decide +kernel
theorem cases9_11_4 : edgeOK1 9 66 true 6 4 = true := by decide +kernel
theorem cases9_11_5 : edgeOK1 9 66 true 6 5 = true := by decide +kernel
theorem cases9_11_6 : edgeOK1 9 66 true 6 6 = true := by decide +kernel
theorem cases9_11_7 : edgeOK1 9 66 true 6 7 = true := by decide +kernel
theorem cases9_11_8 : edgeOK1 9 66 true 6 8 = true := by decide +kernel

theorem cases9_11_ok : ∀ x ∈ cases9_11, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_11_0
  · exact cases9_11_1
  · exact cases9_11_2
  · exact cases9_11_3
  · exact cases9_11_4
  · exact cases9_11_5
  · exact cases9_11_6
  · exact cases9_11_7
  · exact cases9_11_8

def cases9_12 : List (ℕ × ℕ × Bool) := [
  (55, 4, true), (60, 6, false), (61, 1, false), (62, 1, false), (69, 1, false), (70, 1, false),
  (71, 1, false), (73, 1, false), (74, 1, false), (75, 1, false), (75, 6, true), (77, 1, false),
  (78, 1, false), (79, 1, false), (81, 1, false)]

theorem cases9_12_ok : ∀ x ∈ cases9_12, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_13 : List (ℕ × ℕ × Bool) := [
  (100, 5, true)]

theorem cases9_13_0 : edgeOK1 9 100 true 5 0 = true := by decide +kernel
theorem cases9_13_1 : edgeOK1 9 100 true 5 1 = true := by decide +kernel
theorem cases9_13_2 : edgeOK1 9 100 true 5 2 = true := by decide +kernel
theorem cases9_13_3 : edgeOK1 9 100 true 5 3 = true := by decide +kernel
theorem cases9_13_4 : edgeOK1 9 100 true 5 4 = true := by decide +kernel
theorem cases9_13_5 : edgeOK1 9 100 true 5 5 = true := by decide +kernel
theorem cases9_13_6 : edgeOK1 9 100 true 5 6 = true := by decide +kernel
theorem cases9_13_7 : edgeOK1 9 100 true 5 7 = true := by decide +kernel
theorem cases9_13_8 : edgeOK1 9 100 true 5 8 = true := by decide +kernel

theorem cases9_13_ok : ∀ x ∈ cases9_13, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_13_0
  · exact cases9_13_1
  · exact cases9_13_2
  · exact cases9_13_3
  · exact cases9_13_4
  · exact cases9_13_5
  · exact cases9_13_6
  · exact cases9_13_7
  · exact cases9_13_8

def cases9_14 : List (ℕ × ℕ × Bool) := [
  (82, 1, false), (83, 1, false), (85, 1, false), (86, 1, false), (87, 1, false), (89, 1,
  false), (90, 1, false), (91, 1, false), (93, 1, false), (94, 1, false), (95, 1, false), (97,
  1, false), (98, 1, false), (99, 1, false), (100, 5, false), (101, 1, false), (102, 1, false),
  (103, 1, false), (105, 1, false)]

theorem cases9_14_ok : ∀ x ∈ cases9_14, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_15 : List (ℕ × ℕ × Bool) := [
  (110, 2, true)]

theorem cases9_15_0 : edgeOK1 9 110 true 2 0 = true := by decide +kernel
theorem cases9_15_1 : edgeOK1 9 110 true 2 1 = true := by decide +kernel
theorem cases9_15_2 : edgeOK1 9 110 true 2 2 = true := by decide +kernel
theorem cases9_15_3 : edgeOK1 9 110 true 2 3 = true := by decide +kernel
theorem cases9_15_4 : edgeOK1 9 110 true 2 4 = true := by decide +kernel
theorem cases9_15_5 : edgeOK1 9 110 true 2 5 = true := by decide +kernel
theorem cases9_15_6 : edgeOK1 9 110 true 2 6 = true := by decide +kernel
theorem cases9_15_7 : edgeOK1 9 110 true 2 7 = true := by decide +kernel
theorem cases9_15_8 : edgeOK1 9 110 true 2 8 = true := by decide +kernel

theorem cases9_15_ok : ∀ x ∈ cases9_15, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_15_0
  · exact cases9_15_1
  · exact cases9_15_2
  · exact cases9_15_3
  · exact cases9_15_4
  · exact cases9_15_5
  · exact cases9_15_6
  · exact cases9_15_7
  · exact cases9_15_8

def cases9_16 : List (ℕ × ℕ × Bool) := [
  (110, 3, true)]

theorem cases9_16_0 : edgeOK1 9 110 true 3 0 = true := by decide +kernel
theorem cases9_16_1 : edgeOK1 9 110 true 3 1 = true := by decide +kernel
theorem cases9_16_2 : edgeOK1 9 110 true 3 2 = true := by decide +kernel
theorem cases9_16_3 : edgeOK1 9 110 true 3 3 = true := by decide +kernel
theorem cases9_16_4 : edgeOK1 9 110 true 3 4 = true := by decide +kernel
theorem cases9_16_5 : edgeOK1 9 110 true 3 5 = true := by decide +kernel
theorem cases9_16_6 : edgeOK1 9 110 true 3 6 = true := by decide +kernel
theorem cases9_16_7 : edgeOK1 9 110 true 3 7 = true := by decide +kernel
theorem cases9_16_8 : edgeOK1 9 110 true 3 8 = true := by decide +kernel

theorem cases9_16_ok : ∀ x ∈ cases9_16, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_16_0
  · exact cases9_16_1
  · exact cases9_16_2
  · exact cases9_16_3
  · exact cases9_16_4
  · exact cases9_16_5
  · exact cases9_16_6
  · exact cases9_16_7
  · exact cases9_16_8

def cases9_17 : List (ℕ × ℕ × Bool) := [
  (110, 4, true)]

theorem cases9_17_0 : edgeOK1 9 110 true 4 0 = true := by decide +kernel
theorem cases9_17_1 : edgeOK1 9 110 true 4 1 = true := by decide +kernel
theorem cases9_17_2 : edgeOK1 9 110 true 4 2 = true := by decide +kernel
theorem cases9_17_3 : edgeOK1 9 110 true 4 3 = true := by decide +kernel
theorem cases9_17_4 : edgeOK1 9 110 true 4 4 = true := by decide +kernel
theorem cases9_17_5 : edgeOK1 9 110 true 4 5 = true := by decide +kernel
theorem cases9_17_6 : edgeOK1 9 110 true 4 6 = true := by decide +kernel
theorem cases9_17_7 : edgeOK1 9 110 true 4 7 = true := by decide +kernel
theorem cases9_17_8 : edgeOK1 9 110 true 4 8 = true := by decide +kernel

theorem cases9_17_ok : ∀ x ∈ cases9_17, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_17_0
  · exact cases9_17_1
  · exact cases9_17_2
  · exact cases9_17_3
  · exact cases9_17_4
  · exact cases9_17_5
  · exact cases9_17_6
  · exact cases9_17_7
  · exact cases9_17_8

def cases9_18 : List (ℕ × ℕ × Bool) := [
  (106, 1, false), (107, 1, false), (109, 1, false), (110, 1, false), (110, 2, false), (110, 3,
  false), (111, 1, false), (113, 1, false), (114, 1, false), (115, 1, false), (117, 1, false),
  (118, 1, false), (119, 1, false), (120, 1, false), (121, 1, false)]

theorem cases9_18_ok : ∀ x ∈ cases9_18, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_19 : List (ℕ × ℕ × Bool) := [
  (132, 4, true)]

theorem cases9_19_0 : edgeOK1 9 132 true 4 0 = true := by decide +kernel
theorem cases9_19_1 : edgeOK1 9 132 true 4 1 = true := by decide +kernel
theorem cases9_19_2 : edgeOK1 9 132 true 4 2 = true := by decide +kernel
theorem cases9_19_3 : edgeOK1 9 132 true 4 3 = true := by decide +kernel
theorem cases9_19_4 : edgeOK1 9 132 true 4 4 = true := by decide +kernel
theorem cases9_19_5 : edgeOK1 9 132 true 4 5 = true := by decide +kernel
theorem cases9_19_6 : edgeOK1 9 132 true 4 6 = true := by decide +kernel
theorem cases9_19_7 : edgeOK1 9 132 true 4 7 = true := by decide +kernel
theorem cases9_19_8 : edgeOK1 9 132 true 4 8 = true := by decide +kernel

theorem cases9_19_ok : ∀ x ∈ cases9_19, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_19_0
  · exact cases9_19_1
  · exact cases9_19_2
  · exact cases9_19_3
  · exact cases9_19_4
  · exact cases9_19_5
  · exact cases9_19_6
  · exact cases9_19_7
  · exact cases9_19_8

def cases9_20 : List (ℕ × ℕ × Bool) := [
  (122, 1, false), (123, 1, false), (124, 1, false), (125, 1, false), (126, 1, false), (127, 1,
  false), (128, 1, false), (129, 1, false), (130, 1, false), (131, 1, false), (132, 1, false),
  (133, 1, false), (134, 1, false), (135, 1, false)]

theorem cases9_20_ok : ∀ x ∈ cases9_20, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_21 : List (ℕ × ℕ × Bool) := [
  (136, 1, false), (137, 1, false), (138, 1, false), (139, 1, false), (140, 1, false), (141, 1,
  false), (142, 1, false), (143, 1, false), (144, 1, false), (145, 1, false), (146, 1, false),
  (147, 1, false), (148, 1, false), (149, 1, false)]

theorem cases9_21_ok : ∀ x ∈ cases9_21, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_22 : List (ℕ × ℕ × Bool) := [
  (150, 1, false), (151, 1, false), (152, 1, false), (153, 1, false), (154, 1, false), (155, 1,
  false), (156, 1, false), (157, 1, false), (158, 1, false), (159, 1, false), (160, 1, false),
  (161, 1, false), (162, 1, false), (163, 1, false)]

theorem cases9_22_ok : ∀ x ∈ cases9_22, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_23 : List (ℕ × ℕ × Bool) := [
  (164, 1, false), (165, 1, false), (165, 3, false), (165, 3, true), (165, 4, true), (166, 1,
  false), (167, 1, false), (168, 1, false), (169, 1, false), (170, 1, false), (171, 1, false),
  (172, 1, false), (173, 1, false)]

theorem cases9_23_ok : ∀ x ∈ cases9_23, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_24 : List (ℕ × ℕ × Bool) := [
  (174, 1, false), (175, 1, false), (176, 1, false), (177, 1, false), (178, 1, false), (179, 1,
  false), (180, 1, false), (181, 1, false), (182, 1, false), (183, 1, false), (184, 1, false),
  (185, 1, false), (186, 1, false), (187, 1, false)]

theorem cases9_24_ok : ∀ x ∈ cases9_24, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_25 : List (ℕ × ℕ × Bool) := [
  (188, 1, false), (189, 1, false), (190, 1, false), (191, 1, false), (192, 1, false), (193, 1,
  false), (194, 1, false), (195, 1, false), (196, 1, false), (197, 1, false), (198, 1, false),
  (199, 1, false), (200, 1, false), (201, 1, false)]

theorem cases9_25_ok : ∀ x ∈ cases9_25, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_26 : List (ℕ × ℕ × Bool) := [
  (210, 7, true)]

theorem cases9_26_0 : edgeOK1 9 210 true 7 0 = true := by decide +kernel
theorem cases9_26_1 : edgeOK1 9 210 true 7 1 = true := by decide +kernel
theorem cases9_26_2 : edgeOK1 9 210 true 7 2 = true := by decide +kernel
theorem cases9_26_3 : edgeOK1 9 210 true 7 3 = true := by decide +kernel
theorem cases9_26_4 : edgeOK1 9 210 true 7 4 = true := by decide +kernel
theorem cases9_26_5 : edgeOK1 9 210 true 7 5 = true := by decide +kernel
theorem cases9_26_6 : edgeOK1 9 210 true 7 6 = true := by decide +kernel
theorem cases9_26_7 : edgeOK1 9 210 true 7 7 = true := by decide +kernel
theorem cases9_26_8 : edgeOK1 9 210 true 7 8 = true := by decide +kernel

theorem cases9_26_ok : ∀ x ∈ cases9_26, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_26_0
  · exact cases9_26_1
  · exact cases9_26_2
  · exact cases9_26_3
  · exact cases9_26_4
  · exact cases9_26_5
  · exact cases9_26_6
  · exact cases9_26_7
  · exact cases9_26_8

def cases9_27 : List (ℕ × ℕ × Bool) := [
  (202, 1, false), (203, 1, false), (204, 1, false), (205, 1, false), (206, 1, false), (207, 1,
  false), (208, 1, false), (209, 1, false), (210, 1, false), (210, 7, false), (211, 1, false),
  (212, 1, false), (213, 1, false)]

theorem cases9_27_ok : ∀ x ∈ cases9_27, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9_28 : List (ℕ × ℕ × Bool) := [
  (220, 4, true)]

theorem cases9_28_0 : edgeOK1 9 220 true 4 0 = true := by decide +kernel
theorem cases9_28_1 : edgeOK1 9 220 true 4 1 = true := by decide +kernel
theorem cases9_28_2 : edgeOK1 9 220 true 4 2 = true := by decide +kernel
theorem cases9_28_3 : edgeOK1 9 220 true 4 3 = true := by decide +kernel
theorem cases9_28_4 : edgeOK1 9 220 true 4 4 = true := by decide +kernel
theorem cases9_28_5 : edgeOK1 9 220 true 4 5 = true := by decide +kernel
theorem cases9_28_6 : edgeOK1 9 220 true 4 6 = true := by decide +kernel
theorem cases9_28_7 : edgeOK1 9 220 true 4 7 = true := by decide +kernel
theorem cases9_28_8 : edgeOK1 9 220 true 4 8 = true := by decide +kernel

theorem cases9_28_ok : ∀ x ∈ cases9_28, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_28_0
  · exact cases9_28_1
  · exact cases9_28_2
  · exact cases9_28_3
  · exact cases9_28_4
  · exact cases9_28_5
  · exact cases9_28_6
  · exact cases9_28_7
  · exact cases9_28_8

def cases9_29 : List (ℕ × ℕ × Bool) := [
  (330, 3, true)]

theorem cases9_29_0 : edgeOK1 9 330 true 3 0 = true := by decide +kernel
theorem cases9_29_1 : edgeOK1 9 330 true 3 1 = true := by decide +kernel
theorem cases9_29_2 : edgeOK1 9 330 true 3 2 = true := by decide +kernel
theorem cases9_29_3 : edgeOK1 9 330 true 3 3 = true := by decide +kernel
theorem cases9_29_4 : edgeOK1 9 330 true 3 4 = true := by decide +kernel
theorem cases9_29_5 : edgeOK1 9 330 true 3 5 = true := by decide +kernel
theorem cases9_29_6 : edgeOK1 9 330 true 3 6 = true := by decide +kernel
theorem cases9_29_7 : edgeOK1 9 330 true 3 7 = true := by decide +kernel
theorem cases9_29_8 : edgeOK1 9 330 true 3 8 = true := by decide +kernel

theorem cases9_29_ok : ∀ x ∈ cases9_29, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_29_0
  · exact cases9_29_1
  · exact cases9_29_2
  · exact cases9_29_3
  · exact cases9_29_4
  · exact cases9_29_5
  · exact cases9_29_6
  · exact cases9_29_7
  · exact cases9_29_8

def cases9_30 : List (ℕ × ℕ × Bool) := [
  (330, 4, true)]

theorem cases9_30_0 : edgeOK1 9 330 true 4 0 = true := by decide +kernel
theorem cases9_30_1 : edgeOK1 9 330 true 4 1 = true := by decide +kernel
theorem cases9_30_2 : edgeOK1 9 330 true 4 2 = true := by decide +kernel
theorem cases9_30_3 : edgeOK1 9 330 true 4 3 = true := by decide +kernel
theorem cases9_30_4 : edgeOK1 9 330 true 4 4 = true := by decide +kernel
theorem cases9_30_5 : edgeOK1 9 330 true 4 5 = true := by decide +kernel
theorem cases9_30_6 : edgeOK1 9 330 true 4 6 = true := by decide +kernel
theorem cases9_30_7 : edgeOK1 9 330 true 4 7 = true := by decide +kernel
theorem cases9_30_8 : edgeOK1 9 330 true 4 8 = true := by decide +kernel

theorem cases9_30_ok : ∀ x ∈ cases9_30, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_30_0
  · exact cases9_30_1
  · exact cases9_30_2
  · exact cases9_30_3
  · exact cases9_30_4
  · exact cases9_30_5
  · exact cases9_30_6
  · exact cases9_30_7
  · exact cases9_30_8

def cases9_31 : List (ℕ × ℕ × Bool) := [
  (660, 4, true)]

theorem cases9_31_0 : edgeOK1 9 660 true 4 0 = true := by decide +kernel
theorem cases9_31_1 : edgeOK1 9 660 true 4 1 = true := by decide +kernel
theorem cases9_31_2 : edgeOK1 9 660 true 4 2 = true := by decide +kernel
theorem cases9_31_3 : edgeOK1 9 660 true 4 3 = true := by decide +kernel
theorem cases9_31_4 : edgeOK1 9 660 true 4 4 = true := by decide +kernel
theorem cases9_31_5 : edgeOK1 9 660 true 4 5 = true := by decide +kernel
theorem cases9_31_6 : edgeOK1 9 660 true 4 6 = true := by decide +kernel
theorem cases9_31_7 : edgeOK1 9 660 true 4 7 = true := by decide +kernel
theorem cases9_31_8 : edgeOK1 9 660 true 4 8 = true := by decide +kernel

theorem cases9_31_ok : ∀ x ∈ cases9_31, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases9_31_0
  · exact cases9_31_1
  · exact cases9_31_2
  · exact cases9_31_3
  · exact cases9_31_4
  · exact cases9_31_5
  · exact cases9_31_6
  · exact cases9_31_7
  · exact cases9_31_8

def cases9_32 : List (ℕ × ℕ × Bool) := [
  (214, 1, false), (215, 1, false), (216, 1, false), (217, 1, false), (218, 1, false), (219, 1,
  false), (220, 1, false), (221, 1, false), (330, 3, false)]

theorem cases9_32_ok : ∀ x ∈ cases9_32, edgeOK 9 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases9 : List (ℕ × ℕ × Bool) :=
  cases9_0 ++
  (cases9_1 ++
  (cases9_2 ++
  (cases9_3 ++
  (cases9_4 ++
  (cases9_5 ++
  (cases9_6 ++
  (cases9_7 ++
  (cases9_8 ++
  (cases9_9 ++
  (cases9_10 ++
  (cases9_11 ++
  (cases9_12 ++
  (cases9_13 ++
  (cases9_14 ++
  (cases9_15 ++
  (cases9_16 ++
  (cases9_17 ++
  (cases9_18 ++
  (cases9_19 ++
  (cases9_20 ++
  (cases9_21 ++
  (cases9_22 ++
  (cases9_23 ++
  (cases9_24 ++
  (cases9_25 ++
  (cases9_26 ++
  (cases9_27 ++
  (cases9_28 ++
  (cases9_29 ++
  (cases9_30 ++
  (cases9_31 ++
  (cases9_32))))))))))))))))))))))))))))))))

theorem cases9_ok : ∀ x ∈ cases9, edgeOK 9 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases9_0_ok,
  List.forall_mem_append.2 ⟨cases9_1_ok,
  List.forall_mem_append.2 ⟨cases9_2_ok,
  List.forall_mem_append.2 ⟨cases9_3_ok,
  List.forall_mem_append.2 ⟨cases9_4_ok,
  List.forall_mem_append.2 ⟨cases9_5_ok,
  List.forall_mem_append.2 ⟨cases9_6_ok,
  List.forall_mem_append.2 ⟨cases9_7_ok,
  List.forall_mem_append.2 ⟨cases9_8_ok,
  List.forall_mem_append.2 ⟨cases9_9_ok,
  List.forall_mem_append.2 ⟨cases9_10_ok,
  List.forall_mem_append.2 ⟨cases9_11_ok,
  List.forall_mem_append.2 ⟨cases9_12_ok,
  List.forall_mem_append.2 ⟨cases9_13_ok,
  List.forall_mem_append.2 ⟨cases9_14_ok,
  List.forall_mem_append.2 ⟨cases9_15_ok,
  List.forall_mem_append.2 ⟨cases9_16_ok,
  List.forall_mem_append.2 ⟨cases9_17_ok,
  List.forall_mem_append.2 ⟨cases9_18_ok,
  List.forall_mem_append.2 ⟨cases9_19_ok,
  List.forall_mem_append.2 ⟨cases9_20_ok,
  List.forall_mem_append.2 ⟨cases9_21_ok,
  List.forall_mem_append.2 ⟨cases9_22_ok,
  List.forall_mem_append.2 ⟨cases9_23_ok,
  List.forall_mem_append.2 ⟨cases9_24_ok,
  List.forall_mem_append.2 ⟨cases9_25_ok,
  List.forall_mem_append.2 ⟨cases9_26_ok,
  List.forall_mem_append.2 ⟨cases9_27_ok,
  List.forall_mem_append.2 ⟨cases9_28_ok,
  List.forall_mem_append.2 ⟨cases9_29_ok,
  List.forall_mem_append.2 ⟨cases9_30_ok,
  List.forall_mem_append.2 ⟨cases9_31_ok,
  cases9_32_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_9 : ∀ B < 9, killed 9 0 (B + 1) = true := by decide +kernel

theorem quadOK3_9_2 : quadOK3 cases9 9 2 = true := by decide +kernel
theorem quadOK3_9_3 : quadOK3 cases9 9 3 = true := by decide +kernel
theorem quadOK3_9_4 : quadOK3 cases9 9 4 = true := by decide +kernel
theorem quadOK3_9_5 : quadOK3 cases9 9 5 = true := by decide +kernel
theorem quadOK3_9_6 : quadOK3 cases9 9 6 = true := by decide +kernel
theorem quadOK3_9_7 : quadOK3 cases9 9 7 = true := by decide +kernel
theorem linOK3_9_1 : linOK3 cases9 9 1 = true := by decide +kernel
theorem linOK3_9_2 : linOK3 cases9 9 2 = true := by decide +kernel
theorem linOK3_9_3 : linOK3 cases9 9 3 = true := by decide +kernel
theorem linOK3_9_4 : linOK3 cases9 9 4 = true := by decide +kernel
theorem linOK3_9_5 : linOK3 cases9 9 5 = true := by decide +kernel
theorem linOK3_9_6 : linOK3 cases9 9 6 = true := by decide +kernel
theorem threeOK_9 : threeOK cases9 9 = true := by decide +kernel

theorem not_homomesic_len_9 {m : ℕ} (pat : Equiv.Perm (Fin 9)) (adj : Fin (9 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (9 - 1), i.1 + 3 < 9 → adj i = true) ∧
      adj ⟨9 - 3, by omega⟩ = false ∧ adj ⟨9 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (9 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 7) cases9 (by omega) (by omega) killed0_9 ?_ ?_
    threeOK_9 cases9_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_9_2
    · exact quadOK3_9_3
    · exact quadOK3_9_4
    · exact quadOK3_9_5
    · exact quadOK3_9_6
    · exact quadOK3_9_7
  · intro b h1 h2
    interval_cases b
    · exact linOK3_9_1
    · exact linOK3_9_2
    · exact linOK3_9_3
    · exact linOK3_9_4
    · exact linOK3_9_5
    · exact linOK3_9_6

end LehmerHomomesy
