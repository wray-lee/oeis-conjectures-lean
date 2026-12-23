import Proofs.LehmerEdge_Length

/-!
Length 10: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases10_0 : List (ℕ × ℕ × Bool) := [
  (33, 6, true)]

theorem cases10_0_0 : edgeOK1 10 33 true 6 0 = true := by decide +kernel
theorem cases10_0_1 : edgeOK1 10 33 true 6 1 = true := by decide +kernel
theorem cases10_0_2 : edgeOK1 10 33 true 6 2 = true := by decide +kernel
theorem cases10_0_3 : edgeOK1 10 33 true 6 3 = true := by decide +kernel
theorem cases10_0_4 : edgeOK1 10 33 true 6 4 = true := by decide +kernel
theorem cases10_0_5 : edgeOK1 10 33 true 6 5 = true := by decide +kernel
theorem cases10_0_6 : edgeOK1 10 33 true 6 6 = true := by decide +kernel
theorem cases10_0_7 : edgeOK1 10 33 true 6 7 = true := by decide +kernel
theorem cases10_0_8 : edgeOK1 10 33 true 6 8 = true := by decide +kernel
theorem cases10_0_9 : edgeOK1 10 33 true 6 9 = true := by decide +kernel

theorem cases10_0_ok : ∀ x ∈ cases10_0, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases10_0_0
  · exact cases10_0_1
  · exact cases10_0_2
  · exact cases10_0_3
  · exact cases10_0_4
  · exact cases10_0_5
  · exact cases10_0_6
  · exact cases10_0_7
  · exact cases10_0_8
  · exact cases10_0_9

def cases10_1 : List (ℕ × ℕ × Bool) := [
  (22, 8, false), (30, 5, false), (30, 5, true), (30, 6, true), (33, 5, false), (53, 1, false),
  (56, 8, false), (60, 5, false), (60, 5, true), (60, 6, false), (60, 6, true)]

theorem cases10_1_ok : ∀ x ∈ cases10_1, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_2 : List (ℕ × ℕ × Bool) := [
  (61, 1, false), (62, 1, false), (66, 5, false), (66, 5, true), (66, 6, true), (69, 1, false),
  (70, 1, false), (71, 1, false), (73, 1, false)]

theorem cases10_2_ok : ∀ x ∈ cases10_2, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_3 : List (ℕ × ℕ × Bool) := [
  (77, 8, true)]

theorem cases10_3_0 : edgeOK1 10 77 true 8 0 = true := by decide +kernel
theorem cases10_3_1 : edgeOK1 10 77 true 8 1 = true := by decide +kernel
theorem cases10_3_2 : edgeOK1 10 77 true 8 2 = true := by decide +kernel
theorem cases10_3_3 : edgeOK1 10 77 true 8 3 = true := by decide +kernel
theorem cases10_3_4 : edgeOK1 10 77 true 8 4 = true := by decide +kernel
theorem cases10_3_5 : edgeOK1 10 77 true 8 5 = true := by decide +kernel
theorem cases10_3_6 : edgeOK1 10 77 true 8 6 = true := by decide +kernel
theorem cases10_3_7 : edgeOK1 10 77 true 8 7 = true := by decide +kernel
theorem cases10_3_8 : edgeOK1 10 77 true 8 8 = true := by decide +kernel
theorem cases10_3_9 : edgeOK1 10 77 true 8 9 = true := by decide +kernel

theorem cases10_3_ok : ∀ x ∈ cases10_3, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases10_3_0
  · exact cases10_3_1
  · exact cases10_3_2
  · exact cases10_3_3
  · exact cases10_3_4
  · exact cases10_3_5
  · exact cases10_3_6
  · exact cases10_3_7
  · exact cases10_3_8
  · exact cases10_3_9

def cases10_4 : List (ℕ × ℕ × Bool) := [
  (75, 1, false), (77, 1, false), (77, 7, false), (78, 1, false), (79, 1, false), (81, 1,
  false), (83, 1, false)]

theorem cases10_4_ok : ∀ x ∈ cases10_4, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_5 : List (ℕ × ℕ × Bool) := [
  (85, 1, false), (86, 1, false), (87, 1, false), (88, 8, false), (88, 8, true), (89, 1, false),
  (91, 1, false), (93, 1, false), (94, 1, false)]

theorem cases10_5_ok : ∀ x ∈ cases10_5, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_6 : List (ℕ × ℕ × Bool) := [
  (99, 4, true)]

theorem cases10_6_0 : edgeOK1 10 99 true 4 0 = true := by decide +kernel
theorem cases10_6_1 : edgeOK1 10 99 true 4 1 = true := by decide +kernel
theorem cases10_6_2 : edgeOK1 10 99 true 4 2 = true := by decide +kernel
theorem cases10_6_3 : edgeOK1 10 99 true 4 3 = true := by decide +kernel
theorem cases10_6_4 : edgeOK1 10 99 true 4 4 = true := by decide +kernel
theorem cases10_6_5 : edgeOK1 10 99 true 4 5 = true := by decide +kernel
theorem cases10_6_6 : edgeOK1 10 99 true 4 6 = true := by decide +kernel
theorem cases10_6_7 : edgeOK1 10 99 true 4 7 = true := by decide +kernel
theorem cases10_6_8 : edgeOK1 10 99 true 4 8 = true := by decide +kernel
theorem cases10_6_9 : edgeOK1 10 99 true 4 9 = true := by decide +kernel

theorem cases10_6_ok : ∀ x ∈ cases10_6, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases10_6_0
  · exact cases10_6_1
  · exact cases10_6_2
  · exact cases10_6_3
  · exact cases10_6_4
  · exact cases10_6_5
  · exact cases10_6_6
  · exact cases10_6_7
  · exact cases10_6_8
  · exact cases10_6_9

def cases10_7 : List (ℕ × ℕ × Bool) := [
  (99, 6, true)]

theorem cases10_7_0 : edgeOK1 10 99 true 6 0 = true := by decide +kernel
theorem cases10_7_1 : edgeOK1 10 99 true 6 1 = true := by decide +kernel
theorem cases10_7_2 : edgeOK1 10 99 true 6 2 = true := by decide +kernel
theorem cases10_7_3 : edgeOK1 10 99 true 6 3 = true := by decide +kernel
theorem cases10_7_4 : edgeOK1 10 99 true 6 4 = true := by decide +kernel
theorem cases10_7_5 : edgeOK1 10 99 true 6 5 = true := by decide +kernel
theorem cases10_7_6 : edgeOK1 10 99 true 6 6 = true := by decide +kernel
theorem cases10_7_7 : edgeOK1 10 99 true 6 7 = true := by decide +kernel
theorem cases10_7_8 : edgeOK1 10 99 true 6 8 = true := by decide +kernel
theorem cases10_7_9 : edgeOK1 10 99 true 6 9 = true := by decide +kernel

theorem cases10_7_ok : ∀ x ∈ cases10_7, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases10_7_0
  · exact cases10_7_1
  · exact cases10_7_2
  · exact cases10_7_3
  · exact cases10_7_4
  · exact cases10_7_5
  · exact cases10_7_6
  · exact cases10_7_7
  · exact cases10_7_8
  · exact cases10_7_9

def cases10_8 : List (ℕ × ℕ × Bool) := [
  (95, 1, false), (97, 1, false), (99, 1, false), (99, 3, false), (99, 4, false), (99, 7, false)]

theorem cases10_8_ok : ∀ x ∈ cases10_8, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_9 : List (ℕ × ℕ × Bool) := [
  (101, 1, false), (102, 1, false), (103, 1, false), (105, 1, false), (107, 1, false), (109, 1,
  false), (110, 1, false), (111, 1, false)]

theorem cases10_9_ok : ∀ x ∈ cases10_9, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_10 : List (ℕ × ℕ × Bool) := [
  (113, 1, false), (115, 1, false), (117, 1, false), (118, 1, false), (119, 1, false), (121, 1,
  false), (122, 1, false), (123, 1, false)]

theorem cases10_10_ok : ∀ x ∈ cases10_10, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_11 : List (ℕ × ℕ × Bool) := [
  (125, 1, false), (126, 1, false), (127, 1, false), (129, 1, false), (130, 1, false), (131, 1,
  false), (132, 2, false), (132, 3, false), (132, 3, true), (132, 4, true)]

theorem cases10_11_ok : ∀ x ∈ cases10_11, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_12 : List (ℕ × ℕ × Bool) := [
  (133, 1, false), (134, 1, false), (135, 1, false), (137, 1, false), (138, 1, false), (139, 1,
  false), (141, 1, false), (142, 1, false), (143, 1, false)]

theorem cases10_12_ok : ∀ x ∈ cases10_12, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_13 : List (ℕ × ℕ × Bool) := [
  (145, 1, false), (146, 1, false), (147, 1, false), (149, 1, false), (150, 1, false), (151, 1,
  false), (153, 1, false), (154, 1, false), (154, 7, false), (154, 7, true)]

theorem cases10_13_ok : ∀ x ∈ cases10_13, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_14 : List (ℕ × ℕ × Bool) := [
  (154, 8, true), (155, 1, false), (157, 1, false), (158, 1, false), (159, 1, false), (161, 1,
  false), (162, 1, false), (163, 1, false)]

theorem cases10_14_ok : ∀ x ∈ cases10_14, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_15 : List (ℕ × ℕ × Bool) := [
  (165, 6, true)]

theorem cases10_15_0 : edgeOK1 10 165 true 6 0 = true := by decide +kernel
theorem cases10_15_1 : edgeOK1 10 165 true 6 1 = true := by decide +kernel
theorem cases10_15_2 : edgeOK1 10 165 true 6 2 = true := by decide +kernel
theorem cases10_15_3 : edgeOK1 10 165 true 6 3 = true := by decide +kernel
theorem cases10_15_4 : edgeOK1 10 165 true 6 4 = true := by decide +kernel
theorem cases10_15_5 : edgeOK1 10 165 true 6 5 = true := by decide +kernel
theorem cases10_15_6 : edgeOK1 10 165 true 6 6 = true := by decide +kernel
theorem cases10_15_7 : edgeOK1 10 165 true 6 7 = true := by decide +kernel
theorem cases10_15_8 : edgeOK1 10 165 true 6 8 = true := by decide +kernel
theorem cases10_15_9 : edgeOK1 10 165 true 6 9 = true := by decide +kernel

theorem cases10_15_ok : ∀ x ∈ cases10_15, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine edgeOK_of_forall fun v hv => ?_
  interval_cases v
  · exact cases10_15_0
  · exact cases10_15_1
  · exact cases10_15_2
  · exact cases10_15_3
  · exact cases10_15_4
  · exact cases10_15_5
  · exact cases10_15_6
  · exact cases10_15_7
  · exact cases10_15_8
  · exact cases10_15_9

def cases10_16 : List (ℕ × ℕ × Bool) := [
  (165, 1, false), (166, 1, false), (167, 1, false), (169, 1, false), (170, 1, false), (171, 1,
  false), (173, 1, false), (174, 1, false), (175, 1, false)]

theorem cases10_16_ok : ∀ x ∈ cases10_16, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_17 : List (ℕ × ℕ × Bool) := [
  (177, 1, false), (178, 1, false), (179, 1, false), (181, 1, false), (182, 1, false), (183, 1,
  false), (185, 1, false), (186, 1, false), (187, 1, false)]

theorem cases10_17_ok : ∀ x ∈ cases10_17, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_18 : List (ℕ × ℕ × Bool) := [
  (189, 1, false), (190, 1, false), (191, 1, false), (193, 1, false), (194, 1, false), (195, 1,
  false), (197, 1, false), (198, 1, false), (198, 3, false), (198, 3, true)]

theorem cases10_18_ok : ∀ x ∈ cases10_18, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_19 : List (ℕ × ℕ × Bool) := [
  (198, 4, true), (199, 1, false), (201, 1, false), (202, 1, false), (203, 1, false), (205, 1,
  false), (206, 1, false), (207, 1, false)]

theorem cases10_19_ok : ∀ x ∈ cases10_19, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_20 : List (ℕ × ℕ × Bool) := [
  (209, 1, false), (210, 1, false), (211, 1, false), (213, 1, false), (214, 1, false), (215, 1,
  false), (217, 1, false), (218, 1, false), (219, 1, false)]

theorem cases10_20_ok : ∀ x ∈ cases10_20, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_21 : List (ℕ × ℕ × Bool) := [
  (220, 5, true), (220, 6, false), (220, 6, true), (221, 1, false), (222, 1, false), (223, 1,
  false), (225, 1, false), (226, 1, false), (227, 1, false)]

theorem cases10_21_ok : ∀ x ∈ cases10_21, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_22 : List (ℕ × ℕ × Bool) := [
  (229, 1, false), (230, 1, false), (231, 1, false), (233, 1, false), (234, 1, false), (235, 1,
  false), (237, 1, false), (238, 1, false), (239, 1, false)]

theorem cases10_22_ok : ∀ x ∈ cases10_22, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_23 : List (ℕ × ℕ × Bool) := [
  (241, 1, false), (242, 1, false), (243, 1, false), (245, 1, false), (246, 1, false), (247, 1,
  false), (248, 1, false), (249, 1, false), (250, 1, false), (251, 1, false), (252, 1, false)]

theorem cases10_23_ok : ∀ x ∈ cases10_23, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_24 : List (ℕ × ℕ × Bool) := [
  (253, 1, false), (254, 1, false), (255, 1, false), (256, 1, false), (257, 1, false), (258, 1,
  false), (259, 1, false), (260, 1, false), (261, 1, false), (262, 1, false), (263, 1, false),
  (264, 1, false)]

theorem cases10_24_ok : ∀ x ∈ cases10_24, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10_25 : List (ℕ × ℕ × Bool) := [
  (264, 4, true), (265, 1, false), (396, 3, false), (396, 3, true), (396, 4, true), (792, 4,
  true)]

theorem cases10_25_ok : ∀ x ∈ cases10_25, edgeOK 10 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases10 : List (ℕ × ℕ × Bool) :=
  cases10_0 ++
  (cases10_1 ++
  (cases10_2 ++
  (cases10_3 ++
  (cases10_4 ++
  (cases10_5 ++
  (cases10_6 ++
  (cases10_7 ++
  (cases10_8 ++
  (cases10_9 ++
  (cases10_10 ++
  (cases10_11 ++
  (cases10_12 ++
  (cases10_13 ++
  (cases10_14 ++
  (cases10_15 ++
  (cases10_16 ++
  (cases10_17 ++
  (cases10_18 ++
  (cases10_19 ++
  (cases10_20 ++
  (cases10_21 ++
  (cases10_22 ++
  (cases10_23 ++
  (cases10_24 ++
  (cases10_25)))))))))))))))))))))))))

theorem cases10_ok : ∀ x ∈ cases10, edgeOK 10 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases10_0_ok,
  List.forall_mem_append.2 ⟨cases10_1_ok,
  List.forall_mem_append.2 ⟨cases10_2_ok,
  List.forall_mem_append.2 ⟨cases10_3_ok,
  List.forall_mem_append.2 ⟨cases10_4_ok,
  List.forall_mem_append.2 ⟨cases10_5_ok,
  List.forall_mem_append.2 ⟨cases10_6_ok,
  List.forall_mem_append.2 ⟨cases10_7_ok,
  List.forall_mem_append.2 ⟨cases10_8_ok,
  List.forall_mem_append.2 ⟨cases10_9_ok,
  List.forall_mem_append.2 ⟨cases10_10_ok,
  List.forall_mem_append.2 ⟨cases10_11_ok,
  List.forall_mem_append.2 ⟨cases10_12_ok,
  List.forall_mem_append.2 ⟨cases10_13_ok,
  List.forall_mem_append.2 ⟨cases10_14_ok,
  List.forall_mem_append.2 ⟨cases10_15_ok,
  List.forall_mem_append.2 ⟨cases10_16_ok,
  List.forall_mem_append.2 ⟨cases10_17_ok,
  List.forall_mem_append.2 ⟨cases10_18_ok,
  List.forall_mem_append.2 ⟨cases10_19_ok,
  List.forall_mem_append.2 ⟨cases10_20_ok,
  List.forall_mem_append.2 ⟨cases10_21_ok,
  List.forall_mem_append.2 ⟨cases10_22_ok,
  List.forall_mem_append.2 ⟨cases10_23_ok,
  List.forall_mem_append.2 ⟨cases10_24_ok,
  cases10_25_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_10 : ∀ B < 10, killed 10 0 (B + 1) = true := by decide +kernel

theorem quadOK3_10_2 : quadOK3 cases10 10 2 = true := by decide +kernel
theorem quadOK3_10_3 : quadOK3 cases10 10 3 = true := by decide +kernel
theorem quadOK3_10_4 : quadOK3 cases10 10 4 = true := by decide +kernel
theorem quadOK3_10_5 : quadOK3 cases10 10 5 = true := by decide +kernel
theorem quadOK3_10_6 : quadOK3 cases10 10 6 = true := by decide +kernel
theorem quadOK3_10_7 : quadOK3 cases10 10 7 = true := by decide +kernel
theorem quadOK3_10_8 : quadOK3 cases10 10 8 = true := by decide +kernel
theorem linOK3_10_1 : linOK3 cases10 10 1 = true := by decide +kernel
theorem linOK3_10_2 : linOK3 cases10 10 2 = true := by decide +kernel
theorem linOK3_10_3 : linOK3 cases10 10 3 = true := by decide +kernel
theorem linOK3_10_4 : linOK3 cases10 10 4 = true := by decide +kernel
theorem linOK3_10_5 : linOK3 cases10 10 5 = true := by decide +kernel
theorem linOK3_10_6 : linOK3 cases10 10 6 = true := by decide +kernel
theorem linOK3_10_7 : linOK3 cases10 10 7 = true := by decide +kernel
theorem threeOK_10 : threeOK cases10 10 = true := by decide +kernel

theorem not_homomesic_len_10 {m : ℕ} (pat : Equiv.Perm (Fin 10)) (adj : Fin (10 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (10 - 1), i.1 + 3 < 10 → adj i = true) ∧
      adj ⟨10 - 3, by omega⟩ = false ∧ adj ⟨10 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (10 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 8) cases10 (by omega) (by omega) killed0_10 ?_ ?_
    threeOK_10 cases10_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_10_2
    · exact quadOK3_10_3
    · exact quadOK3_10_4
    · exact quadOK3_10_5
    · exact quadOK3_10_6
    · exact quadOK3_10_7
    · exact quadOK3_10_8
  · intro b h1 h2
    interval_cases b
    · exact linOK3_10_1
    · exact linOK3_10_2
    · exact linOK3_10_3
    · exact linOK3_10_4
    · exact linOK3_10_5
    · exact linOK3_10_6
    · exact linOK3_10_7

end LehmerHomomesy
