import Proofs.LehmerEdge_Length

/-!
Length 11: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases11_0 : List (ℕ × ℕ × Bool) := [
  (26, 5, true)]

theorem cases11_0_0 : edgeOK1 11 26 true 5 0 = true := by decide +kernel
theorem cases11_0_1 : edgeOK1 11 26 true 5 1 = true := by decide +kernel
theorem cases11_0_2 : edgeOK1 11 26 true 5 2 = true := by decide +kernel
theorem cases11_0_3 : edgeOK1 11 26 true 5 3 = true := by decide +kernel
theorem cases11_0_4 : edgeOK1 11 26 true 5 4 = true := by decide +kernel
theorem cases11_0_5 : edgeOK1 11 26 true 5 5 = true := by decide +kernel
theorem cases11_0_6 : edgeOK1 11 26 true 5 6 = true := by decide +kernel
theorem cases11_0_7 : edgeOK1 11 26 true 5 7 = true := by decide +kernel
theorem cases11_0_8 : edgeOK1 11 26 true 5 8 = true := by decide +kernel
theorem cases11_0_9 : edgeOK1 11 26 true 5 9 = true := by decide +kernel
theorem cases11_0_10 : edgeOK1 11 26 true 5 10 = true := by decide +kernel

theorem cases11_0_ok : ∀ x ∈ cases11_0, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_0_0
  · exact cases11_0_1
  · exact cases11_0_2
  · exact cases11_0_3
  · exact cases11_0_4
  · exact cases11_0_5
  · exact cases11_0_6
  · exact cases11_0_7
  · exact cases11_0_8
  · exact cases11_0_9
  · exact cases11_0_10

def cases11_1 : List (ℕ × ℕ × Bool) := [
  (26, 6, true)]

theorem cases11_1_0 : edgeOK1 11 26 true 6 0 = true := by decide +kernel
theorem cases11_1_1 : edgeOK1 11 26 true 6 1 = true := by decide +kernel
theorem cases11_1_2 : edgeOK1 11 26 true 6 2 = true := by decide +kernel
theorem cases11_1_3 : edgeOK1 11 26 true 6 3 = true := by decide +kernel
theorem cases11_1_4 : edgeOK1 11 26 true 6 4 = true := by decide +kernel
theorem cases11_1_5 : edgeOK1 11 26 true 6 5 = true := by decide +kernel
theorem cases11_1_6 : edgeOK1 11 26 true 6 6 = true := by decide +kernel
theorem cases11_1_7 : edgeOK1 11 26 true 6 7 = true := by decide +kernel
theorem cases11_1_8 : edgeOK1 11 26 true 6 8 = true := by decide +kernel
theorem cases11_1_9 : edgeOK1 11 26 true 6 9 = true := by decide +kernel
theorem cases11_1_10 : edgeOK1 11 26 true 6 10 = true := by decide +kernel

theorem cases11_1_ok : ∀ x ∈ cases11_1, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_1_0
  · exact cases11_1_1
  · exact cases11_1_2
  · exact cases11_1_3
  · exact cases11_1_4
  · exact cases11_1_5
  · exact cases11_1_6
  · exact cases11_1_7
  · exact cases11_1_8
  · exact cases11_1_9
  · exact cases11_1_10

def cases11_2 : List (ℕ × ℕ × Bool) := [
  (26, 9, true)]

theorem cases11_2_0 : edgeOK1 11 26 true 9 0 = true := by decide +kernel
theorem cases11_2_1 : edgeOK1 11 26 true 9 1 = true := by decide +kernel
theorem cases11_2_2 : edgeOK1 11 26 true 9 2 = true := by decide +kernel
theorem cases11_2_3 : edgeOK1 11 26 true 9 3 = true := by decide +kernel
theorem cases11_2_4 : edgeOK1 11 26 true 9 4 = true := by decide +kernel
theorem cases11_2_5 : edgeOK1 11 26 true 9 5 = true := by decide +kernel
theorem cases11_2_6 : edgeOK1 11 26 true 9 6 = true := by decide +kernel
theorem cases11_2_7 : edgeOK1 11 26 true 9 7 = true := by decide +kernel
theorem cases11_2_8 : edgeOK1 11 26 true 9 8 = true := by decide +kernel
theorem cases11_2_9 : edgeOK1 11 26 true 9 9 = true := by decide +kernel
theorem cases11_2_10 : edgeOK1 11 26 true 9 10 = true := by decide +kernel

theorem cases11_2_ok : ∀ x ∈ cases11_2, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_2_0
  · exact cases11_2_1
  · exact cases11_2_2
  · exact cases11_2_3
  · exact cases11_2_4
  · exact cases11_2_5
  · exact cases11_2_6
  · exact cases11_2_7
  · exact cases11_2_8
  · exact cases11_2_9
  · exact cases11_2_10

def cases11_3 : List (ℕ × ℕ × Bool) := [
  (30, 5, true)]

theorem cases11_3_0 : edgeOK1 11 30 true 5 0 = true := by decide +kernel
theorem cases11_3_1 : edgeOK1 11 30 true 5 1 = true := by decide +kernel
theorem cases11_3_2 : edgeOK1 11 30 true 5 2 = true := by decide +kernel
theorem cases11_3_3 : edgeOK1 11 30 true 5 3 = true := by decide +kernel
theorem cases11_3_4 : edgeOK1 11 30 true 5 4 = true := by decide +kernel
theorem cases11_3_5 : edgeOK1 11 30 true 5 5 = true := by decide +kernel
theorem cases11_3_6 : edgeOK1 11 30 true 5 6 = true := by decide +kernel
theorem cases11_3_7 : edgeOK1 11 30 true 5 7 = true := by decide +kernel
theorem cases11_3_8 : edgeOK1 11 30 true 5 8 = true := by decide +kernel
theorem cases11_3_9 : edgeOK1 11 30 true 5 9 = true := by decide +kernel
theorem cases11_3_10 : edgeOK1 11 30 true 5 10 = true := by decide +kernel

theorem cases11_3_ok : ∀ x ∈ cases11_3, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_3_0
  · exact cases11_3_1
  · exact cases11_3_2
  · exact cases11_3_3
  · exact cases11_3_4
  · exact cases11_3_5
  · exact cases11_3_6
  · exact cases11_3_7
  · exact cases11_3_8
  · exact cases11_3_9
  · exact cases11_3_10

def cases11_4 : List (ℕ × ℕ × Bool) := [
  (30, 6, true)]

theorem cases11_4_0 : edgeOK1 11 30 true 6 0 = true := by decide +kernel
theorem cases11_4_1 : edgeOK1 11 30 true 6 1 = true := by decide +kernel
theorem cases11_4_2 : edgeOK1 11 30 true 6 2 = true := by decide +kernel
theorem cases11_4_3 : edgeOK1 11 30 true 6 3 = true := by decide +kernel
theorem cases11_4_4 : edgeOK1 11 30 true 6 4 = true := by decide +kernel
theorem cases11_4_5 : edgeOK1 11 30 true 6 5 = true := by decide +kernel
theorem cases11_4_6 : edgeOK1 11 30 true 6 6 = true := by decide +kernel
theorem cases11_4_7 : edgeOK1 11 30 true 6 7 = true := by decide +kernel
theorem cases11_4_8 : edgeOK1 11 30 true 6 8 = true := by decide +kernel
theorem cases11_4_9 : edgeOK1 11 30 true 6 9 = true := by decide +kernel
theorem cases11_4_10 : edgeOK1 11 30 true 6 10 = true := by decide +kernel

theorem cases11_4_ok : ∀ x ∈ cases11_4, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_4_0
  · exact cases11_4_1
  · exact cases11_4_2
  · exact cases11_4_3
  · exact cases11_4_4
  · exact cases11_4_5
  · exact cases11_4_6
  · exact cases11_4_7
  · exact cases11_4_8
  · exact cases11_4_9
  · exact cases11_4_10

def cases11_5 : List (ℕ × ℕ × Bool) := [
  (26, 4, false), (26, 5, false), (26, 8, false), (26, 9, false), (30, 5, false)]

theorem cases11_5_ok : ∀ x ∈ cases11_5, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_6 : List (ℕ × ℕ × Bool) := [
  (56, 7, true)]

theorem cases11_6_0 : edgeOK1 11 56 true 7 0 = true := by decide +kernel
theorem cases11_6_1 : edgeOK1 11 56 true 7 1 = true := by decide +kernel
theorem cases11_6_2 : edgeOK1 11 56 true 7 2 = true := by decide +kernel
theorem cases11_6_3 : edgeOK1 11 56 true 7 3 = true := by decide +kernel
theorem cases11_6_4 : edgeOK1 11 56 true 7 4 = true := by decide +kernel
theorem cases11_6_5 : edgeOK1 11 56 true 7 5 = true := by decide +kernel
theorem cases11_6_6 : edgeOK1 11 56 true 7 6 = true := by decide +kernel
theorem cases11_6_7 : edgeOK1 11 56 true 7 7 = true := by decide +kernel
theorem cases11_6_8 : edgeOK1 11 56 true 7 8 = true := by decide +kernel
theorem cases11_6_9 : edgeOK1 11 56 true 7 9 = true := by decide +kernel
theorem cases11_6_10 : edgeOK1 11 56 true 7 10 = true := by decide +kernel

theorem cases11_6_ok : ∀ x ∈ cases11_6, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_6_0
  · exact cases11_6_1
  · exact cases11_6_2
  · exact cases11_6_3
  · exact cases11_6_4
  · exact cases11_6_5
  · exact cases11_6_6
  · exact cases11_6_7
  · exact cases11_6_8
  · exact cases11_6_9
  · exact cases11_6_10

def cases11_7 : List (ℕ × ℕ × Bool) := [
  (60, 5, true)]

theorem cases11_7_0 : edgeOK1 11 60 true 5 0 = true := by decide +kernel
theorem cases11_7_1 : edgeOK1 11 60 true 5 1 = true := by decide +kernel
theorem cases11_7_2 : edgeOK1 11 60 true 5 2 = true := by decide +kernel
theorem cases11_7_3 : edgeOK1 11 60 true 5 3 = true := by decide +kernel
theorem cases11_7_4 : edgeOK1 11 60 true 5 4 = true := by decide +kernel
theorem cases11_7_5 : edgeOK1 11 60 true 5 5 = true := by decide +kernel
theorem cases11_7_6 : edgeOK1 11 60 true 5 6 = true := by decide +kernel
theorem cases11_7_7 : edgeOK1 11 60 true 5 7 = true := by decide +kernel
theorem cases11_7_8 : edgeOK1 11 60 true 5 8 = true := by decide +kernel
theorem cases11_7_9 : edgeOK1 11 60 true 5 9 = true := by decide +kernel
theorem cases11_7_10 : edgeOK1 11 60 true 5 10 = true := by decide +kernel

theorem cases11_7_ok : ∀ x ∈ cases11_7, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_7_0
  · exact cases11_7_1
  · exact cases11_7_2
  · exact cases11_7_3
  · exact cases11_7_4
  · exact cases11_7_5
  · exact cases11_7_6
  · exact cases11_7_7
  · exact cases11_7_8
  · exact cases11_7_9
  · exact cases11_7_10

def cases11_8 : List (ℕ × ℕ × Bool) := [
  (60, 6, true)]

theorem cases11_8_0 : edgeOK1 11 60 true 6 0 = true := by decide +kernel
theorem cases11_8_1 : edgeOK1 11 60 true 6 1 = true := by decide +kernel
theorem cases11_8_2 : edgeOK1 11 60 true 6 2 = true := by decide +kernel
theorem cases11_8_3 : edgeOK1 11 60 true 6 3 = true := by decide +kernel
theorem cases11_8_4 : edgeOK1 11 60 true 6 4 = true := by decide +kernel
theorem cases11_8_5 : edgeOK1 11 60 true 6 5 = true := by decide +kernel
theorem cases11_8_6 : edgeOK1 11 60 true 6 6 = true := by decide +kernel
theorem cases11_8_7 : edgeOK1 11 60 true 6 7 = true := by decide +kernel
theorem cases11_8_8 : edgeOK1 11 60 true 6 8 = true := by decide +kernel
theorem cases11_8_9 : edgeOK1 11 60 true 6 9 = true := by decide +kernel
theorem cases11_8_10 : edgeOK1 11 60 true 6 10 = true := by decide +kernel

theorem cases11_8_ok : ∀ x ∈ cases11_8, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_8_0
  · exact cases11_8_1
  · exact cases11_8_2
  · exact cases11_8_3
  · exact cases11_8_4
  · exact cases11_8_5
  · exact cases11_8_6
  · exact cases11_8_7
  · exact cases11_8_8
  · exact cases11_8_9
  · exact cases11_8_10

def cases11_9 : List (ℕ × ℕ × Bool) := [
  (39, 6, true), (53, 1, false), (60, 5, false), (60, 6, false), (61, 1, false), (62, 1, false),
  (65, 6, true), (69, 1, false)]

theorem cases11_9_ok : ∀ x ∈ cases11_9, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_10 : List (ℕ × ℕ × Bool) := [
  (78, 2, true)]

theorem cases11_10_0 : edgeOK1 11 78 true 2 0 = true := by decide +kernel
theorem cases11_10_1 : edgeOK1 11 78 true 2 1 = true := by decide +kernel
theorem cases11_10_2 : edgeOK1 11 78 true 2 2 = true := by decide +kernel
theorem cases11_10_3 : edgeOK1 11 78 true 2 3 = true := by decide +kernel
theorem cases11_10_4 : edgeOK1 11 78 true 2 4 = true := by decide +kernel
theorem cases11_10_5 : edgeOK1 11 78 true 2 5 = true := by decide +kernel
theorem cases11_10_6 : edgeOK1 11 78 true 2 6 = true := by decide +kernel
theorem cases11_10_7 : edgeOK1 11 78 true 2 7 = true := by decide +kernel
theorem cases11_10_8 : edgeOK1 11 78 true 2 8 = true := by decide +kernel
theorem cases11_10_9 : edgeOK1 11 78 true 2 9 = true := by decide +kernel
theorem cases11_10_10 : edgeOK1 11 78 true 2 10 = true := by decide +kernel

theorem cases11_10_ok : ∀ x ∈ cases11_10, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_10_0
  · exact cases11_10_1
  · exact cases11_10_2
  · exact cases11_10_3
  · exact cases11_10_4
  · exact cases11_10_5
  · exact cases11_10_6
  · exact cases11_10_7
  · exact cases11_10_8
  · exact cases11_10_9
  · exact cases11_10_10

def cases11_11 : List (ℕ × ℕ × Bool) := [
  (78, 3, true)]

theorem cases11_11_0 : edgeOK1 11 78 true 3 0 = true := by decide +kernel
theorem cases11_11_1 : edgeOK1 11 78 true 3 1 = true := by decide +kernel
theorem cases11_11_2 : edgeOK1 11 78 true 3 2 = true := by decide +kernel
theorem cases11_11_3 : edgeOK1 11 78 true 3 3 = true := by decide +kernel
theorem cases11_11_4 : edgeOK1 11 78 true 3 4 = true := by decide +kernel
theorem cases11_11_5 : edgeOK1 11 78 true 3 5 = true := by decide +kernel
theorem cases11_11_6 : edgeOK1 11 78 true 3 6 = true := by decide +kernel
theorem cases11_11_7 : edgeOK1 11 78 true 3 7 = true := by decide +kernel
theorem cases11_11_8 : edgeOK1 11 78 true 3 8 = true := by decide +kernel
theorem cases11_11_9 : edgeOK1 11 78 true 3 9 = true := by decide +kernel
theorem cases11_11_10 : edgeOK1 11 78 true 3 10 = true := by decide +kernel

theorem cases11_11_ok : ∀ x ∈ cases11_11, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_11_0
  · exact cases11_11_1
  · exact cases11_11_2
  · exact cases11_11_3
  · exact cases11_11_4
  · exact cases11_11_5
  · exact cases11_11_6
  · exact cases11_11_7
  · exact cases11_11_8
  · exact cases11_11_9
  · exact cases11_11_10

def cases11_12 : List (ℕ × ℕ × Bool) := [
  (78, 4, true)]

theorem cases11_12_0 : edgeOK1 11 78 true 4 0 = true := by decide +kernel
theorem cases11_12_1 : edgeOK1 11 78 true 4 1 = true := by decide +kernel
theorem cases11_12_2 : edgeOK1 11 78 true 4 2 = true := by decide +kernel
theorem cases11_12_3 : edgeOK1 11 78 true 4 3 = true := by decide +kernel
theorem cases11_12_4 : edgeOK1 11 78 true 4 4 = true := by decide +kernel
theorem cases11_12_5 : edgeOK1 11 78 true 4 5 = true := by decide +kernel
theorem cases11_12_6 : edgeOK1 11 78 true 4 6 = true := by decide +kernel
theorem cases11_12_7 : edgeOK1 11 78 true 4 7 = true := by decide +kernel
theorem cases11_12_8 : edgeOK1 11 78 true 4 8 = true := by decide +kernel
theorem cases11_12_9 : edgeOK1 11 78 true 4 9 = true := by decide +kernel
theorem cases11_12_10 : edgeOK1 11 78 true 4 10 = true := by decide +kernel

theorem cases11_12_ok : ∀ x ∈ cases11_12, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_12_0
  · exact cases11_12_1
  · exact cases11_12_2
  · exact cases11_12_3
  · exact cases11_12_4
  · exact cases11_12_5
  · exact cases11_12_6
  · exact cases11_12_7
  · exact cases11_12_8
  · exact cases11_12_9
  · exact cases11_12_10

def cases11_13 : List (ℕ × ℕ × Bool) := [
  (78, 6, true)]

theorem cases11_13_0 : edgeOK1 11 78 true 6 0 = true := by decide +kernel
theorem cases11_13_1 : edgeOK1 11 78 true 6 1 = true := by decide +kernel
theorem cases11_13_2 : edgeOK1 11 78 true 6 2 = true := by decide +kernel
theorem cases11_13_3 : edgeOK1 11 78 true 6 3 = true := by decide +kernel
theorem cases11_13_4 : edgeOK1 11 78 true 6 4 = true := by decide +kernel
theorem cases11_13_5 : edgeOK1 11 78 true 6 5 = true := by decide +kernel
theorem cases11_13_6 : edgeOK1 11 78 true 6 6 = true := by decide +kernel
theorem cases11_13_7 : edgeOK1 11 78 true 6 7 = true := by decide +kernel
theorem cases11_13_8 : edgeOK1 11 78 true 6 8 = true := by decide +kernel
theorem cases11_13_9 : edgeOK1 11 78 true 6 9 = true := by decide +kernel
theorem cases11_13_10 : edgeOK1 11 78 true 6 10 = true := by decide +kernel

theorem cases11_13_ok : ∀ x ∈ cases11_13, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_13_0
  · exact cases11_13_1
  · exact cases11_13_2
  · exact cases11_13_3
  · exact cases11_13_4
  · exact cases11_13_5
  · exact cases11_13_6
  · exact cases11_13_7
  · exact cases11_13_8
  · exact cases11_13_9
  · exact cases11_13_10

def cases11_14 : List (ℕ × ℕ × Bool) := [
  (70, 1, false), (71, 1, false), (73, 1, false), (75, 1, false), (77, 1, false), (78, 1,
  false), (78, 2, false), (78, 3, false), (78, 8, false), (79, 1, false), (81, 1, false), (83,
  1, false), (85, 1, false)]

theorem cases11_14_ok : ∀ x ∈ cases11_14, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_15 : List (ℕ × ℕ × Bool) := [
  (90, 6, true)]

theorem cases11_15_0 : edgeOK1 11 90 true 6 0 = true := by decide +kernel
theorem cases11_15_1 : edgeOK1 11 90 true 6 1 = true := by decide +kernel
theorem cases11_15_2 : edgeOK1 11 90 true 6 2 = true := by decide +kernel
theorem cases11_15_3 : edgeOK1 11 90 true 6 3 = true := by decide +kernel
theorem cases11_15_4 : edgeOK1 11 90 true 6 4 = true := by decide +kernel
theorem cases11_15_5 : edgeOK1 11 90 true 6 5 = true := by decide +kernel
theorem cases11_15_6 : edgeOK1 11 90 true 6 6 = true := by decide +kernel
theorem cases11_15_7 : edgeOK1 11 90 true 6 7 = true := by decide +kernel
theorem cases11_15_8 : edgeOK1 11 90 true 6 8 = true := by decide +kernel
theorem cases11_15_9 : edgeOK1 11 90 true 6 9 = true := by decide +kernel
theorem cases11_15_10 : edgeOK1 11 90 true 6 10 = true := by decide +kernel

theorem cases11_15_ok : ∀ x ∈ cases11_15, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_15_0
  · exact cases11_15_1
  · exact cases11_15_2
  · exact cases11_15_3
  · exact cases11_15_4
  · exact cases11_15_5
  · exact cases11_15_6
  · exact cases11_15_7
  · exact cases11_15_8
  · exact cases11_15_9
  · exact cases11_15_10

def cases11_16 : List (ℕ × ℕ × Bool) := [
  (86, 1, false), (87, 1, false), (89, 1, false), (91, 1, false), (91, 8, false), (91, 8, true),
  (93, 1, false), (94, 1, false), (95, 1, false), (97, 1, false), (99, 1, false), (101, 1,
  false), (102, 1, false), (103, 1, false), (105, 1, false), (107, 1, false), (109, 1, false)]

theorem cases11_16_ok : ∀ x ∈ cases11_16, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_17 : List (ℕ × ℕ × Bool) := [
  (110, 1, false), (111, 1, false), (113, 1, false), (115, 1, false), (117, 1, false), (117, 3,
  false), (117, 3, true), (117, 4, false), (117, 4, true), (118, 1, false), (119, 1, false),
  (121, 1, false), (122, 1, false), (123, 1, false)]

theorem cases11_17_ok : ∀ x ∈ cases11_17, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_18 : List (ℕ × ℕ × Bool) := [
  (130, 6, true)]

theorem cases11_18_0 : edgeOK1 11 130 true 6 0 = true := by decide +kernel
theorem cases11_18_1 : edgeOK1 11 130 true 6 1 = true := by decide +kernel
theorem cases11_18_2 : edgeOK1 11 130 true 6 2 = true := by decide +kernel
theorem cases11_18_3 : edgeOK1 11 130 true 6 3 = true := by decide +kernel
theorem cases11_18_4 : edgeOK1 11 130 true 6 4 = true := by decide +kernel
theorem cases11_18_5 : edgeOK1 11 130 true 6 5 = true := by decide +kernel
theorem cases11_18_6 : edgeOK1 11 130 true 6 6 = true := by decide +kernel
theorem cases11_18_7 : edgeOK1 11 130 true 6 7 = true := by decide +kernel
theorem cases11_18_8 : edgeOK1 11 130 true 6 8 = true := by decide +kernel
theorem cases11_18_9 : edgeOK1 11 130 true 6 9 = true := by decide +kernel
theorem cases11_18_10 : edgeOK1 11 130 true 6 10 = true := by decide +kernel

theorem cases11_18_ok : ∀ x ∈ cases11_18, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_18_0
  · exact cases11_18_1
  · exact cases11_18_2
  · exact cases11_18_3
  · exact cases11_18_4
  · exact cases11_18_5
  · exact cases11_18_6
  · exact cases11_18_7
  · exact cases11_18_8
  · exact cases11_18_9
  · exact cases11_18_10

def cases11_19 : List (ℕ × ℕ × Bool) := [
  (125, 1, false), (126, 1, false), (127, 1, false), (129, 1, false), (130, 1, false), (131, 1,
  false), (133, 1, false), (134, 1, false), (135, 1, false), (137, 1, false), (138, 1, false),
  (139, 1, false), (141, 1, false), (142, 1, false)]

theorem cases11_19_ok : ∀ x ∈ cases11_19, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_20 : List (ℕ × ℕ × Bool) := [
  (156, 3, true)]

theorem cases11_20_0 : edgeOK1 11 156 true 3 0 = true := by decide +kernel
theorem cases11_20_1 : edgeOK1 11 156 true 3 1 = true := by decide +kernel
theorem cases11_20_2 : edgeOK1 11 156 true 3 2 = true := by decide +kernel
theorem cases11_20_3 : edgeOK1 11 156 true 3 3 = true := by decide +kernel
theorem cases11_20_4 : edgeOK1 11 156 true 3 4 = true := by decide +kernel
theorem cases11_20_5 : edgeOK1 11 156 true 3 5 = true := by decide +kernel
theorem cases11_20_6 : edgeOK1 11 156 true 3 6 = true := by decide +kernel
theorem cases11_20_7 : edgeOK1 11 156 true 3 7 = true := by decide +kernel
theorem cases11_20_8 : edgeOK1 11 156 true 3 8 = true := by decide +kernel
theorem cases11_20_9 : edgeOK1 11 156 true 3 9 = true := by decide +kernel
theorem cases11_20_10 : edgeOK1 11 156 true 3 10 = true := by decide +kernel

theorem cases11_20_ok : ∀ x ∈ cases11_20, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_20_0
  · exact cases11_20_1
  · exact cases11_20_2
  · exact cases11_20_3
  · exact cases11_20_4
  · exact cases11_20_5
  · exact cases11_20_6
  · exact cases11_20_7
  · exact cases11_20_8
  · exact cases11_20_9
  · exact cases11_20_10

def cases11_21 : List (ℕ × ℕ × Bool) := [
  (156, 4, true)]

theorem cases11_21_0 : edgeOK1 11 156 true 4 0 = true := by decide +kernel
theorem cases11_21_1 : edgeOK1 11 156 true 4 1 = true := by decide +kernel
theorem cases11_21_2 : edgeOK1 11 156 true 4 2 = true := by decide +kernel
theorem cases11_21_3 : edgeOK1 11 156 true 4 3 = true := by decide +kernel
theorem cases11_21_4 : edgeOK1 11 156 true 4 4 = true := by decide +kernel
theorem cases11_21_5 : edgeOK1 11 156 true 4 5 = true := by decide +kernel
theorem cases11_21_6 : edgeOK1 11 156 true 4 6 = true := by decide +kernel
theorem cases11_21_7 : edgeOK1 11 156 true 4 7 = true := by decide +kernel
theorem cases11_21_8 : edgeOK1 11 156 true 4 8 = true := by decide +kernel
theorem cases11_21_9 : edgeOK1 11 156 true 4 9 = true := by decide +kernel
theorem cases11_21_10 : edgeOK1 11 156 true 4 10 = true := by decide +kernel

theorem cases11_21_ok : ∀ x ∈ cases11_21, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_21_0
  · exact cases11_21_1
  · exact cases11_21_2
  · exact cases11_21_3
  · exact cases11_21_4
  · exact cases11_21_5
  · exact cases11_21_6
  · exact cases11_21_7
  · exact cases11_21_8
  · exact cases11_21_9
  · exact cases11_21_10

def cases11_22 : List (ℕ × ℕ × Bool) := [
  (143, 1, false), (145, 1, false), (146, 1, false), (147, 1, false), (149, 1, false), (150, 1,
  false), (151, 1, false), (153, 1, false), (154, 1, false), (155, 1, false), (156, 2, false),
  (156, 3, false)]

theorem cases11_22_ok : ∀ x ∈ cases11_22, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_23 : List (ℕ × ℕ × Bool) := [
  (156, 5, true)]

theorem cases11_23_0 : edgeOK1 11 156 true 5 0 = true := by decide +kernel
theorem cases11_23_1 : edgeOK1 11 156 true 5 1 = true := by decide +kernel
theorem cases11_23_2 : edgeOK1 11 156 true 5 2 = true := by decide +kernel
theorem cases11_23_3 : edgeOK1 11 156 true 5 3 = true := by decide +kernel
theorem cases11_23_4 : edgeOK1 11 156 true 5 4 = true := by decide +kernel
theorem cases11_23_5 : edgeOK1 11 156 true 5 5 = true := by decide +kernel
theorem cases11_23_6 : edgeOK1 11 156 true 5 6 = true := by decide +kernel
theorem cases11_23_7 : edgeOK1 11 156 true 5 7 = true := by decide +kernel
theorem cases11_23_8 : edgeOK1 11 156 true 5 8 = true := by decide +kernel
theorem cases11_23_9 : edgeOK1 11 156 true 5 9 = true := by decide +kernel
theorem cases11_23_10 : edgeOK1 11 156 true 5 10 = true := by decide +kernel

theorem cases11_23_ok : ∀ x ∈ cases11_23, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_23_0
  · exact cases11_23_1
  · exact cases11_23_2
  · exact cases11_23_3
  · exact cases11_23_4
  · exact cases11_23_5
  · exact cases11_23_6
  · exact cases11_23_7
  · exact cases11_23_8
  · exact cases11_23_9
  · exact cases11_23_10

def cases11_24 : List (ℕ × ℕ × Bool) := [
  (156, 5, false), (157, 1, false), (158, 1, false), (159, 1, false), (161, 1, false), (162, 1,
  false), (163, 1, false), (165, 1, false), (166, 1, false), (167, 1, false), (169, 1, false),
  (170, 1, false), (171, 1, false), (173, 1, false)]

theorem cases11_24_ok : ∀ x ∈ cases11_24, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_25 : List (ℕ × ℕ × Bool) := [
  (174, 1, false), (175, 1, false), (177, 1, false), (178, 1, false), (179, 1, false), (181, 1,
  false), (182, 1, false), (183, 1, false), (185, 1, false), (186, 1, false), (187, 1, false),
  (189, 1, false), (190, 1, false), (191, 1, false)]

theorem cases11_25_ok : ∀ x ∈ cases11_25, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_26 : List (ℕ × ℕ × Bool) := [
  (193, 1, false), (194, 1, false), (195, 1, false), (197, 1, false), (198, 1, false), (199, 1,
  false), (201, 1, false), (202, 1, false), (203, 1, false), (205, 1, false), (206, 1, false),
  (207, 1, false), (209, 1, false), (210, 1, false)]

theorem cases11_26_ok : ∀ x ∈ cases11_26, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_27 : List (ℕ × ℕ × Bool) := [
  (211, 1, false), (213, 1, false), (214, 1, false), (215, 1, false), (217, 1, false), (218, 1,
  false), (219, 1, false), (221, 1, false), (222, 1, false), (223, 1, false), (225, 1, false),
  (226, 1, false), (227, 1, false), (229, 1, false)]

theorem cases11_27_ok : ∀ x ∈ cases11_27, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_28 : List (ℕ × ℕ × Bool) := [
  (230, 1, false), (231, 1, false), (233, 1, false), (234, 1, false), (235, 1, false), (237, 1,
  false), (238, 1, false), (239, 1, false), (241, 1, false), (242, 1, false), (243, 1, false),
  (245, 1, false), (246, 1, false), (247, 1, false)]

theorem cases11_28_ok : ∀ x ∈ cases11_28, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_29 : List (ℕ × ℕ × Bool) := [
  (248, 1, false), (249, 1, false), (250, 1, false), (251, 1, false), (252, 1, false), (253, 1,
  false), (254, 1, false), (255, 1, false), (256, 1, false), (257, 1, false)]

theorem cases11_29_ok : ∀ x ∈ cases11_29, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_30 : List (ℕ × ℕ × Bool) := [
  (258, 1, false), (259, 1, false), (260, 1, false), (261, 1, false), (262, 1, false), (263, 1,
  false), (264, 1, false), (265, 1, false), (266, 1, false), (267, 1, false)]

theorem cases11_30_ok : ∀ x ∈ cases11_30, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_31 : List (ℕ × ℕ × Bool) := [
  (268, 1, false), (269, 1, false), (270, 1, false), (271, 1, false), (272, 1, false), (273, 1,
  false), (273, 8, false), (273, 8, true), (274, 1, false), (275, 1, false)]

theorem cases11_31_ok : ∀ x ∈ cases11_31, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_32 : List (ℕ × ℕ × Bool) := [
  (276, 1, false), (277, 1, false), (278, 1, false), (279, 1, false), (280, 1, false), (281, 1,
  false), (282, 1, false), (283, 1, false), (284, 1, false), (285, 1, false)]

theorem cases11_32_ok : ∀ x ∈ cases11_32, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_33 : List (ℕ × ℕ × Bool) := [
  (286, 1, false), (287, 1, false), (288, 1, false), (289, 1, false), (290, 1, false), (291, 1,
  false), (292, 1, false), (293, 1, false), (294, 1, false), (295, 1, false)]

theorem cases11_33_ok : ∀ x ∈ cases11_33, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_34 : List (ℕ × ℕ × Bool) := [
  (296, 1, false), (297, 1, false), (298, 1, false), (299, 1, false), (300, 1, false), (301, 1,
  false), (302, 1, false), (303, 1, false), (304, 1, false), (305, 1, false)]

theorem cases11_34_ok : ∀ x ∈ cases11_34, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11_35 : List (ℕ × ℕ × Bool) := [
  (312, 4, true)]

theorem cases11_35_0 : edgeOK1 11 312 true 4 0 = true := by decide +kernel
theorem cases11_35_1 : edgeOK1 11 312 true 4 1 = true := by decide +kernel
theorem cases11_35_2 : edgeOK1 11 312 true 4 2 = true := by decide +kernel
theorem cases11_35_3 : edgeOK1 11 312 true 4 3 = true := by decide +kernel
theorem cases11_35_4 : edgeOK1 11 312 true 4 4 = true := by decide +kernel
theorem cases11_35_5 : edgeOK1 11 312 true 4 5 = true := by decide +kernel
theorem cases11_35_6 : edgeOK1 11 312 true 4 6 = true := by decide +kernel
theorem cases11_35_7 : edgeOK1 11 312 true 4 7 = true := by decide +kernel
theorem cases11_35_8 : edgeOK1 11 312 true 4 8 = true := by decide +kernel
theorem cases11_35_9 : edgeOK1 11 312 true 4 9 = true := by decide +kernel
theorem cases11_35_10 : edgeOK1 11 312 true 4 10 = true := by decide +kernel

theorem cases11_35_ok : ∀ x ∈ cases11_35, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_35_0
  · exact cases11_35_1
  · exact cases11_35_2
  · exact cases11_35_3
  · exact cases11_35_4
  · exact cases11_35_5
  · exact cases11_35_6
  · exact cases11_35_7
  · exact cases11_35_8
  · exact cases11_35_9
  · exact cases11_35_10

def cases11_36 : List (ℕ × ℕ × Bool) := [
  (468, 3, true)]

theorem cases11_36_0 : edgeOK1 11 468 true 3 0 = true := by decide +kernel
theorem cases11_36_1 : edgeOK1 11 468 true 3 1 = true := by decide +kernel
theorem cases11_36_2 : edgeOK1 11 468 true 3 2 = true := by decide +kernel
theorem cases11_36_3 : edgeOK1 11 468 true 3 3 = true := by decide +kernel
theorem cases11_36_4 : edgeOK1 11 468 true 3 4 = true := by decide +kernel
theorem cases11_36_5 : edgeOK1 11 468 true 3 5 = true := by decide +kernel
theorem cases11_36_6 : edgeOK1 11 468 true 3 6 = true := by decide +kernel
theorem cases11_36_7 : edgeOK1 11 468 true 3 7 = true := by decide +kernel
theorem cases11_36_8 : edgeOK1 11 468 true 3 8 = true := by decide +kernel
theorem cases11_36_9 : edgeOK1 11 468 true 3 9 = true := by decide +kernel
theorem cases11_36_10 : edgeOK1 11 468 true 3 10 = true := by decide +kernel

theorem cases11_36_ok : ∀ x ∈ cases11_36, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_36_0
  · exact cases11_36_1
  · exact cases11_36_2
  · exact cases11_36_3
  · exact cases11_36_4
  · exact cases11_36_5
  · exact cases11_36_6
  · exact cases11_36_7
  · exact cases11_36_8
  · exact cases11_36_9
  · exact cases11_36_10

def cases11_37 : List (ℕ × ℕ × Bool) := [
  (468, 4, true)]

theorem cases11_37_0 : edgeOK1 11 468 true 4 0 = true := by decide +kernel
theorem cases11_37_1 : edgeOK1 11 468 true 4 1 = true := by decide +kernel
theorem cases11_37_2 : edgeOK1 11 468 true 4 2 = true := by decide +kernel
theorem cases11_37_3 : edgeOK1 11 468 true 4 3 = true := by decide +kernel
theorem cases11_37_4 : edgeOK1 11 468 true 4 4 = true := by decide +kernel
theorem cases11_37_5 : edgeOK1 11 468 true 4 5 = true := by decide +kernel
theorem cases11_37_6 : edgeOK1 11 468 true 4 6 = true := by decide +kernel
theorem cases11_37_7 : edgeOK1 11 468 true 4 7 = true := by decide +kernel
theorem cases11_37_8 : edgeOK1 11 468 true 4 8 = true := by decide +kernel
theorem cases11_37_9 : edgeOK1 11 468 true 4 9 = true := by decide +kernel
theorem cases11_37_10 : edgeOK1 11 468 true 4 10 = true := by decide +kernel

theorem cases11_37_ok : ∀ x ∈ cases11_37, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_37_0
  · exact cases11_37_1
  · exact cases11_37_2
  · exact cases11_37_3
  · exact cases11_37_4
  · exact cases11_37_5
  · exact cases11_37_6
  · exact cases11_37_7
  · exact cases11_37_8
  · exact cases11_37_9
  · exact cases11_37_10

def cases11_38 : List (ℕ × ℕ × Bool) := [
  (936, 4, true)]

theorem cases11_38_0 : edgeOK1 11 936 true 4 0 = true := by decide +kernel
theorem cases11_38_1 : edgeOK1 11 936 true 4 1 = true := by decide +kernel
theorem cases11_38_2 : edgeOK1 11 936 true 4 2 = true := by decide +kernel
theorem cases11_38_3 : edgeOK1 11 936 true 4 3 = true := by decide +kernel
theorem cases11_38_4 : edgeOK1 11 936 true 4 4 = true := by decide +kernel
theorem cases11_38_5 : edgeOK1 11 936 true 4 5 = true := by decide +kernel
theorem cases11_38_6 : edgeOK1 11 936 true 4 6 = true := by decide +kernel
theorem cases11_38_7 : edgeOK1 11 936 true 4 7 = true := by decide +kernel
theorem cases11_38_8 : edgeOK1 11 936 true 4 8 = true := by decide +kernel
theorem cases11_38_9 : edgeOK1 11 936 true 4 9 = true := by decide +kernel
theorem cases11_38_10 : edgeOK1 11 936 true 4 10 = true := by decide +kernel

theorem cases11_38_ok : ∀ x ∈ cases11_38, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases11_38_0
  · exact cases11_38_1
  · exact cases11_38_2
  · exact cases11_38_3
  · exact cases11_38_4
  · exact cases11_38_5
  · exact cases11_38_6
  · exact cases11_38_7
  · exact cases11_38_8
  · exact cases11_38_9
  · exact cases11_38_10

def cases11_39 : List (ℕ × ℕ × Bool) := [
  (306, 1, false), (307, 1, false), (308, 1, false), (309, 1, false), (310, 1, false), (311, 1,
  false), (312, 1, false), (313, 1, false), (468, 3, false)]

theorem cases11_39_ok : ∀ x ∈ cases11_39, edgeOK 11 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases11 : List (ℕ × ℕ × Bool) :=
  cases11_0 ++
  (cases11_1 ++
  (cases11_2 ++
  (cases11_3 ++
  (cases11_4 ++
  (cases11_5 ++
  (cases11_6 ++
  (cases11_7 ++
  (cases11_8 ++
  (cases11_9 ++
  (cases11_10 ++
  (cases11_11 ++
  (cases11_12 ++
  (cases11_13 ++
  (cases11_14 ++
  (cases11_15 ++
  (cases11_16 ++
  (cases11_17 ++
  (cases11_18 ++
  (cases11_19 ++
  (cases11_20 ++
  (cases11_21 ++
  (cases11_22 ++
  (cases11_23 ++
  (cases11_24 ++
  (cases11_25 ++
  (cases11_26 ++
  (cases11_27 ++
  (cases11_28 ++
  (cases11_29 ++
  (cases11_30 ++
  (cases11_31 ++
  (cases11_32 ++
  (cases11_33 ++
  (cases11_34 ++
  (cases11_35 ++
  (cases11_36 ++
  (cases11_37 ++
  (cases11_38 ++
  (cases11_39)))))))))))))))))))))))))))))))))))))))

theorem cases11_ok : ∀ x ∈ cases11, edgeOK 11 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases11_0_ok,
  List.forall_mem_append.2 ⟨cases11_1_ok,
  List.forall_mem_append.2 ⟨cases11_2_ok,
  List.forall_mem_append.2 ⟨cases11_3_ok,
  List.forall_mem_append.2 ⟨cases11_4_ok,
  List.forall_mem_append.2 ⟨cases11_5_ok,
  List.forall_mem_append.2 ⟨cases11_6_ok,
  List.forall_mem_append.2 ⟨cases11_7_ok,
  List.forall_mem_append.2 ⟨cases11_8_ok,
  List.forall_mem_append.2 ⟨cases11_9_ok,
  List.forall_mem_append.2 ⟨cases11_10_ok,
  List.forall_mem_append.2 ⟨cases11_11_ok,
  List.forall_mem_append.2 ⟨cases11_12_ok,
  List.forall_mem_append.2 ⟨cases11_13_ok,
  List.forall_mem_append.2 ⟨cases11_14_ok,
  List.forall_mem_append.2 ⟨cases11_15_ok,
  List.forall_mem_append.2 ⟨cases11_16_ok,
  List.forall_mem_append.2 ⟨cases11_17_ok,
  List.forall_mem_append.2 ⟨cases11_18_ok,
  List.forall_mem_append.2 ⟨cases11_19_ok,
  List.forall_mem_append.2 ⟨cases11_20_ok,
  List.forall_mem_append.2 ⟨cases11_21_ok,
  List.forall_mem_append.2 ⟨cases11_22_ok,
  List.forall_mem_append.2 ⟨cases11_23_ok,
  List.forall_mem_append.2 ⟨cases11_24_ok,
  List.forall_mem_append.2 ⟨cases11_25_ok,
  List.forall_mem_append.2 ⟨cases11_26_ok,
  List.forall_mem_append.2 ⟨cases11_27_ok,
  List.forall_mem_append.2 ⟨cases11_28_ok,
  List.forall_mem_append.2 ⟨cases11_29_ok,
  List.forall_mem_append.2 ⟨cases11_30_ok,
  List.forall_mem_append.2 ⟨cases11_31_ok,
  List.forall_mem_append.2 ⟨cases11_32_ok,
  List.forall_mem_append.2 ⟨cases11_33_ok,
  List.forall_mem_append.2 ⟨cases11_34_ok,
  List.forall_mem_append.2 ⟨cases11_35_ok,
  List.forall_mem_append.2 ⟨cases11_36_ok,
  List.forall_mem_append.2 ⟨cases11_37_ok,
  List.forall_mem_append.2 ⟨cases11_38_ok,
  cases11_39_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_11 : ∀ B < 11, killed 11 0 (B + 1) = true := by decide +kernel

theorem quadOK3_11_2 : quadOK3 cases11 11 2 = true := by decide +kernel
theorem quadOK3_11_3 : quadOK3 cases11 11 3 = true := by decide +kernel
theorem quadOK3_11_4 : quadOK3 cases11 11 4 = true := by decide +kernel
theorem quadOK3_11_5 : quadOK3 cases11 11 5 = true := by decide +kernel
theorem quadOK3_11_6 : quadOK3 cases11 11 6 = true := by decide +kernel
theorem quadOK3_11_7 : quadOK3 cases11 11 7 = true := by decide +kernel
theorem quadOK3_11_8 : quadOK3 cases11 11 8 = true := by decide +kernel
theorem quadOK3_11_9 : quadOK3 cases11 11 9 = true := by decide +kernel
theorem linOK3_11_1 : linOK3 cases11 11 1 = true := by decide +kernel
theorem linOK3_11_2 : linOK3 cases11 11 2 = true := by decide +kernel
theorem linOK3_11_3 : linOK3 cases11 11 3 = true := by decide +kernel
theorem linOK3_11_4 : linOK3 cases11 11 4 = true := by decide +kernel
theorem linOK3_11_5 : linOK3 cases11 11 5 = true := by decide +kernel
theorem linOK3_11_6 : linOK3 cases11 11 6 = true := by decide +kernel
theorem linOK3_11_7 : linOK3 cases11 11 7 = true := by decide +kernel
theorem linOK3_11_8 : linOK3 cases11 11 8 = true := by decide +kernel
theorem threeOK_11 : threeOK cases11 11 = true := by decide +kernel

theorem not_homomesic_len_11 {m : ℕ} (pat : Equiv.Perm (Fin 11)) (adj : Fin (11 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (11 - 1), i.1 + 3 < 11 → adj i = true) ∧
      adj ⟨11 - 3, by omega⟩ = false ∧ adj ⟨11 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (11 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 9) cases11 (by omega) (by omega) killed0_11 ?_ ?_
    threeOK_11 cases11_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_11_2
    · exact quadOK3_11_3
    · exact quadOK3_11_4
    · exact quadOK3_11_5
    · exact quadOK3_11_6
    · exact quadOK3_11_7
    · exact quadOK3_11_8
    · exact quadOK3_11_9
  · intro b h1 h2
    interval_cases b
    · exact linOK3_11_1
    · exact linOK3_11_2
    · exact linOK3_11_3
    · exact linOK3_11_4
    · exact linOK3_11_5
    · exact linOK3_11_6
    · exact linOK3_11_7
    · exact linOK3_11_8

end LehmerHomomesy
