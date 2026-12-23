import Proofs.LehmerEdge_Length

/-!
Length 6: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases6_0 : List (ℕ × ℕ × Bool) := [
  (3, 1, false), (3, 3, false), (3, 4, false), (3, 4, true), (4, 2, false), (4, 3, false), (4,
  3, true), (4, 4, false), (4, 4, true), (5, 1, false), (6, 1, false), (6, 3, false), (6, 3,
  true), (6, 4, false), (6, 4, true), (7, 1, false)]

theorem cases6_0_ok : ∀ x ∈ cases6_0, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_1 : List (ℕ × ℕ × Bool) := [
  (7, 1, true), (7, 2, false), (7, 2, true), (7, 3, false)]

theorem cases6_1_ok : ∀ x ∈ cases6_1, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_2 : List (ℕ × ℕ × Bool) := [
  (7, 3, true), (7, 4, false), (7, 4, true), (9, 1, false), (10, 1, false), (11, 1, false), (12,
  1, false), (12, 3, false)]

theorem cases6_2_ok : ∀ x ∈ cases6_2, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_3 : List (ℕ × ℕ × Bool) := [
  (12, 3, true), (12, 4, false), (12, 4, true), (13, 1, false), (14, 1, false), (14, 2, false),
  (14, 2, true), (14, 3, false), (14, 3, true), (14, 4, false), (14, 4, true), (15, 1, false),
  (16, 1, false), (16, 4, false), (16, 4, true), (17, 1, false), (18, 1, false), (19, 1, false),
  (20, 1, false), (21, 1, false), (21, 3, false)]

theorem cases6_3_ok : ∀ x ∈ cases6_3, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_4 : List (ℕ × ℕ × Bool) := [
  (21, 3, true), (21, 4, false), (21, 4, true), (22, 1, false), (23, 1, false), (24, 1, false),
  (24, 3, false), (24, 3, true), (24, 4, false)]

theorem cases6_4_ok : ∀ x ∈ cases6_4, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_5 : List (ℕ × ℕ × Bool) := [
  (24, 4, true), (25, 1, false), (26, 1, false), (27, 1, false), (28, 1, false), (28, 2, false),
  (28, 2, true), (28, 3, false), (28, 3, true), (28, 4, false), (28, 4, true), (29, 1, false),
  (30, 1, false), (31, 1, false), (32, 1, false), (33, 1, false), (34, 1, false), (35, 1,
  false), (36, 1, false), (37, 1, false), (38, 1, false), (39, 1, false), (40, 1, false), (41,
  1, false), (42, 1, false), (42, 3, false), (42, 3, true), (42, 4, true), (43, 1, false), (44,
  1, false), (45, 1, false), (46, 1, false), (47, 1, false), (48, 1, false)]

theorem cases6_5_ok : ∀ x ∈ cases6_5, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_6 : List (ℕ × ℕ × Bool) := [
  (48, 4, true), (49, 1, false), (50, 1, false), (51, 1, false), (52, 1, false), (53, 1, false),
  (54, 1, false), (55, 1, false), (56, 1, false), (56, 2, false), (56, 2, true), (56, 3, false),
  (56, 3, true), (56, 4, true), (57, 1, false), (58, 1, false), (59, 1, false), (60, 1, false),
  (61, 1, false), (62, 1, false), (63, 1, false), (64, 1, false), (65, 1, false), (66, 1,
  false), (67, 1, false), (68, 1, false), (69, 1, false), (70, 1, false), (71, 1, false), (72,
  1, false), (73, 1, false), (74, 1, false), (75, 1, false), (76, 1, false)]

theorem cases6_6_ok : ∀ x ∈ cases6_6, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_7 : List (ℕ × ℕ × Bool) := [
  (77, 1, false), (78, 1, false), (79, 1, false), (80, 1, false), (81, 1, false), (82, 1,
  false), (83, 1, false), (84, 1, false), (84, 3, false), (84, 3, true), (84, 4, true), (85, 1,
  false), (86, 1, false), (87, 1, false), (88, 1, false), (89, 1, false), (90, 1, false), (91,
  1, false), (92, 1, false), (93, 1, false), (94, 1, false), (95, 1, false), (96, 1, false),
  (97, 1, false), (98, 1, false), (99, 1, false), (100, 1, false), (101, 1, false), (102, 1,
  false), (103, 1, false), (104, 1, false), (105, 1, false), (106, 1, false), (107, 1, false),
  (108, 1, false)]

theorem cases6_7_ok : ∀ x ∈ cases6_7, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6_8 : List (ℕ × ℕ × Bool) := [
  (109, 1, false), (110, 1, false), (111, 1, false), (112, 1, false), (112, 4, true), (113, 1,
  false), (168, 3, false), (168, 3, true), (168, 4, true), (336, 4, true)]

theorem cases6_8_ok : ∀ x ∈ cases6_8, edgeOK 6 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases6 : List (ℕ × ℕ × Bool) :=
  cases6_0 ++
  (cases6_1 ++
  (cases6_2 ++
  (cases6_3 ++
  (cases6_4 ++
  (cases6_5 ++
  (cases6_6 ++
  (cases6_7 ++
  (cases6_8))))))))

theorem cases6_ok : ∀ x ∈ cases6, edgeOK 6 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases6_0_ok,
  List.forall_mem_append.2 ⟨cases6_1_ok,
  List.forall_mem_append.2 ⟨cases6_2_ok,
  List.forall_mem_append.2 ⟨cases6_3_ok,
  List.forall_mem_append.2 ⟨cases6_4_ok,
  List.forall_mem_append.2 ⟨cases6_5_ok,
  List.forall_mem_append.2 ⟨cases6_6_ok,
  List.forall_mem_append.2 ⟨cases6_7_ok,
  cases6_8_ok⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_6 : ∀ B < 6, killed 6 0 (B + 1) = true := by decide +kernel

theorem quadOK3_6_2 : quadOK3 cases6 6 2 = true := by decide +kernel
theorem quadOK3_6_3 : quadOK3 cases6 6 3 = true := by decide +kernel
theorem quadOK3_6_4 : quadOK3 cases6 6 4 = true := by decide +kernel
theorem linOK3_6_1 : linOK3 cases6 6 1 = true := by decide +kernel
theorem linOK3_6_2 : linOK3 cases6 6 2 = true := by decide +kernel
theorem linOK3_6_3 : linOK3 cases6 6 3 = true := by decide +kernel
theorem threeOK_6 : threeOK cases6 6 = true := by decide +kernel

theorem not_homomesic_len_6 {m : ℕ} (pat : Equiv.Perm (Fin 6)) (adj : Fin (6 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (6 - 1), i.1 + 3 < 6 → adj i = true) ∧
      adj ⟨6 - 3, by omega⟩ = false ∧ adj ⟨6 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (6 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_tests (K := 4) cases6 (by omega) (by omega) killed0_6 ?_ ?_
    threeOK_6 cases6_ok pat adj hadj
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_6_2
    · exact quadOK3_6_3
    · exact quadOK3_6_4
  · intro b h1 h2
    interval_cases b
    · exact linOK3_6_1
    · exact linOK3_6_2
    · exact linOK3_6_3

end LehmerHomomesy
