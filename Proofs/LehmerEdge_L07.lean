import Proofs.LehmerEdge_Length
import Proofs.LehmerEdge_K7Case

/-!
Length 7: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases7_0 : List (ℕ × ℕ × Bool) := [
  (1, 3, false), (1, 4, true), (2, 1, false), (2, 2, true), (2, 4, false), (2, 5, false)]

theorem cases7_0_ok : ∀ x ∈ cases7_0, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_1 : List (ℕ × ℕ × Bool) := [
  (2, 5, true), (3, 1, false), (3, 2, true), (3, 3, false), (3, 4, false), (3, 4, true), (3, 5,
  false), (3, 5, true)]

theorem cases7_1_ok : ∀ x ∈ cases7_1, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_2 : List (ℕ × ℕ × Bool) := [
  (4, 2, false), (4, 3, false), (4, 3, true), (4, 4, false)]

theorem cases7_2_ok : ∀ x ∈ cases7_2, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_3 : List (ℕ × ℕ × Bool) := [
  (4, 4, true), (4, 5, false)]

theorem cases7_3_ok : ∀ x ∈ cases7_3, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_4 : List (ℕ × ℕ × Bool) := [
  (4, 5, true), (5, 1, false), (5, 5, false), (5, 5, true), (6, 1, false), (6, 2, false)]

theorem cases7_4_ok : ∀ x ∈ cases7_4, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_5 : List (ℕ × ℕ × Bool) := [
  (6, 2, true), (6, 3, false)]

theorem cases7_5_ok : ∀ x ∈ cases7_5, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_6 : List (ℕ × ℕ × Bool) := [
  (6, 3, true), (6, 4, false)]

theorem cases7_6_ok : ∀ x ∈ cases7_6, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_7 : List (ℕ × ℕ × Bool) := [
  (6, 4, true), (6, 5, false)]

theorem cases7_7_ok : ∀ x ∈ cases7_7, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_8 : List (ℕ × ℕ × Bool) := [
  (6, 5, true), (7, 1, false), (9, 1, false), (9, 2, false), (9, 2, true), (9, 3, false), (9, 3,
  true), (9, 4, false), (9, 4, true), (9, 5, false)]

theorem cases7_8_ok : ∀ x ∈ cases7_8, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_9 : List (ℕ × ℕ × Bool) := [
  (9, 5, true), (10, 1, false), (10, 5, false), (10, 5, true), (11, 1, false), (12, 1, false)]

theorem cases7_9_ok : ∀ x ∈ cases7_9, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_10 : List (ℕ × ℕ × Bool) := [
  (12, 2, false), (12, 2, true), (12, 3, false)]

theorem cases7_10_ok : ∀ x ∈ cases7_10, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_11 : List (ℕ × ℕ × Bool) := [
  (12, 3, true), (12, 4, false)]

theorem cases7_11_ok : ∀ x ∈ cases7_11, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_12 : List (ℕ × ℕ × Bool) := [
  (12, 4, true), (12, 5, false)]

theorem cases7_12_ok : ∀ x ∈ cases7_12, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_13 : List (ℕ × ℕ × Bool) := [
  (12, 5, true), (13, 1, false), (14, 1, false), (15, 1, false), (15, 5, false), (15, 5, true),
  (16, 1, false), (16, 2, false)]

theorem cases7_13_ok : ∀ x ∈ cases7_13, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_14 : List (ℕ × ℕ × Bool) := [
  (16, 2, true), (16, 3, false)]

theorem cases7_14_ok : ∀ x ∈ cases7_14, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_15 : List (ℕ × ℕ × Bool) := [
  (16, 3, true), (16, 4, false)]

theorem cases7_15_ok : ∀ x ∈ cases7_15, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_16 : List (ℕ × ℕ × Bool) := [
  (16, 4, true), (16, 5, false)]

theorem cases7_16_ok : ∀ x ∈ cases7_16, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_17 : List (ℕ × ℕ × Bool) := [
  (16, 5, true), (17, 1, false), (18, 1, false), (18, 2, false)]

theorem cases7_17_ok : ∀ x ∈ cases7_17, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_18 : List (ℕ × ℕ × Bool) := [
  (18, 2, true), (18, 3, false)]

theorem cases7_18_ok : ∀ x ∈ cases7_18, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_19 : List (ℕ × ℕ × Bool) := [
  (18, 3, true), (18, 4, false)]

theorem cases7_19_ok : ∀ x ∈ cases7_19, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_20 : List (ℕ × ℕ × Bool) := [
  (18, 4, true), (18, 5, false)]

theorem cases7_20_ok : ∀ x ∈ cases7_20, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_21 : List (ℕ × ℕ × Bool) := [
  (18, 5, true), (19, 1, false), (20, 1, false), (20, 5, false)]

theorem cases7_21_ok : ∀ x ∈ cases7_21, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_22 : List (ℕ × ℕ × Bool) := [
  (20, 5, true), (21, 1, false), (22, 1, false), (23, 1, false), (24, 1, false), (24, 2, false)]

theorem cases7_22_ok : ∀ x ∈ cases7_22, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_23 : List (ℕ × ℕ × Bool) := [
  (24, 2, true), (24, 3, false)]

theorem cases7_23_ok : ∀ x ∈ cases7_23, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_24 : List (ℕ × ℕ × Bool) := [
  (24, 3, true), (24, 4, false)]

theorem cases7_24_ok : ∀ x ∈ cases7_24, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_25 : List (ℕ × ℕ × Bool) := [
  (24, 4, true), (24, 5, false)]

theorem cases7_25_ok : ∀ x ∈ cases7_25, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_26 : List (ℕ × ℕ × Bool) := [
  (24, 5, true), (25, 1, false), (26, 1, false), (27, 1, false), (27, 3, false), (27, 3, true),
  (27, 4, false), (27, 4, true)]

theorem cases7_26_ok : ∀ x ∈ cases7_26, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_27 : List (ℕ × ℕ × Bool) := [
  (28, 1, false), (29, 1, false), (30, 1, false), (31, 1, false), (32, 1, false), (32, 4,
  false), (32, 4, true)]

theorem cases7_27_ok : ∀ x ∈ cases7_27, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_28 : List (ℕ × ℕ × Bool) := [
  (32, 5, false), (32, 5, true), (33, 1, false), (34, 1, false), (35, 1, false), (36, 1, false),
  (36, 2, false)]

theorem cases7_28_ok : ∀ x ∈ cases7_28, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_29 : List (ℕ × ℕ × Bool) := [
  (36, 2, true), (36, 3, false)]

theorem cases7_29_ok : ∀ x ∈ cases7_29, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_30 : List (ℕ × ℕ × Bool) := [
  (36, 3, true), (36, 4, false)]

theorem cases7_30_ok : ∀ x ∈ cases7_30, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_31 : List (ℕ × ℕ × Bool) := [
  (36, 4, true), (36, 5, false)]

theorem cases7_31_ok : ∀ x ∈ cases7_31, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_32 : List (ℕ × ℕ × Bool) := [
  (36, 5, true), (37, 1, false), (38, 1, false), (39, 1, false), (40, 1, false), (40, 5, false)]

theorem cases7_32_ok : ∀ x ∈ cases7_32, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_33 : List (ℕ × ℕ × Bool) := [
  (40, 5, true), (41, 1, false), (42, 1, false), (43, 1, false), (44, 1, false), (45, 1, false),
  (46, 1, false), (47, 1, false)]

theorem cases7_33_ok : ∀ x ∈ cases7_33, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_34 : List (ℕ × ℕ × Bool) := [
  (48, 1, false), (48, 4, true), (49, 1, false), (50, 1, false), (51, 1, false), (52, 1, false),
  (53, 1, false), (54, 1, false)]

theorem cases7_34_ok : ∀ x ∈ cases7_34, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_35 : List (ℕ × ℕ × Bool) := [
  (54, 3, false), (54, 3, true)]

theorem cases7_35_ok : ∀ x ∈ cases7_35, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_36 : List (ℕ × ℕ × Bool) := [
  (54, 4, true), (55, 1, false), (56, 1, false), (57, 1, false), (58, 1, false), (59, 1, false),
  (60, 1, false), (61, 1, false)]

theorem cases7_36_ok : ∀ x ∈ cases7_36, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_37 : List (ℕ × ℕ × Bool) := [
  (62, 1, false), (63, 1, false), (64, 1, false), (65, 1, false), (66, 1, false), (67, 1,
  false), (68, 1, false), (69, 1, false), (70, 1, false), (71, 1, false), (72, 1, false), (72,
  2, false)]

theorem cases7_37_ok : ∀ x ∈ cases7_37, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_38 : List (ℕ × ℕ × Bool) := [
  (72, 2, true), (72, 3, false)]

theorem cases7_38_ok : ∀ x ∈ cases7_38, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_39 : List (ℕ × ℕ × Bool) := [
  (72, 3, true)]

theorem cases7_39_ok : ∀ x ∈ cases7_39, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_40 : List (ℕ × ℕ × Bool) := [
  (72, 4, true), (73, 1, false), (74, 1, false), (75, 1, false), (76, 1, false), (77, 1, false),
  (78, 1, false), (79, 1, false)]

theorem cases7_40_ok : ∀ x ∈ cases7_40, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_41 : List (ℕ × ℕ × Bool) := [
  (80, 1, false), (81, 1, false), (82, 1, false), (83, 1, false), (84, 1, false), (85, 1,
  false), (86, 1, false), (87, 1, false), (88, 1, false), (89, 1, false), (90, 1, false), (91,
  1, false), (92, 1, false), (93, 1, false), (94, 1, false), (95, 1, false), (96, 1, false),
  (96, 5, false)]

theorem cases7_41_ok : ∀ x ∈ cases7_41, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_42 : List (ℕ × ℕ × Bool) := [
  (96, 5, true), (97, 1, false), (98, 1, false), (99, 1, false), (100, 1, false), (101, 1,
  false), (102, 1, false), (103, 1, false)]

theorem cases7_42_ok : ∀ x ∈ cases7_42, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_43 : List (ℕ × ℕ × Bool) := [
  (104, 1, false), (105, 1, false), (106, 1, false), (107, 1, false), (108, 1, false), (108, 3,
  false), (108, 3, true)]

theorem cases7_43_ok : ∀ x ∈ cases7_43, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_44 : List (ℕ × ℕ × Bool) := [
  (108, 4, true), (109, 1, false), (110, 1, false), (111, 1, false), (112, 1, false), (113, 1,
  false), (114, 1, false), (115, 1, false)]

theorem cases7_44_ok : ∀ x ∈ cases7_44, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_45 : List (ℕ × ℕ × Bool) := [
  (116, 1, false), (117, 1, false), (118, 1, false), (119, 1, false), (120, 1, false), (121, 1,
  false), (122, 1, false), (123, 1, false), (124, 1, false), (125, 1, false), (126, 1, false),
  (127, 1, false), (128, 1, false), (129, 1, false), (130, 1, false), (131, 1, false), (132, 1,
  false), (133, 1, false), (134, 1, false), (135, 1, false), (136, 1, false), (137, 1, false),
  (138, 1, false), (139, 1, false), (140, 1, false), (141, 1, false)]

theorem cases7_45_ok : ∀ x ∈ cases7_45, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_46 : List (ℕ × ℕ × Bool) := [
  (142, 1, false), (143, 1, false), (144, 1, false), (144, 4, true), (145, 1, false)]

theorem cases7_46_ok : ∀ x ∈ cases7_46, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_47 : List (ℕ × ℕ × Bool) := [
  (160, 5, true), (216, 3, false)]

theorem cases7_47_ok : ∀ x ∈ cases7_47, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_48 : List (ℕ × ℕ × Bool) := [
  (216, 3, true)]

theorem cases7_48_ok : ∀ x ∈ cases7_48, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_49 : List (ℕ × ℕ × Bool) := [
  (216, 4, true)]

theorem cases7_49_ok : ∀ x ∈ cases7_49, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7_50 : List (ℕ × ℕ × Bool) := [
  (432, 4, true)]

theorem cases7_50_ok : ∀ x ∈ cases7_50, edgeOK 7 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases7 : List (ℕ × ℕ × Bool) :=
  cases7_0 ++
  (cases7_1 ++
  (cases7_2 ++
  (cases7_3 ++
  (cases7_4 ++
  (cases7_5 ++
  (cases7_6 ++
  (cases7_7 ++
  (cases7_8 ++
  (cases7_9 ++
  (cases7_10 ++
  (cases7_11 ++
  (cases7_12 ++
  (cases7_13 ++
  (cases7_14 ++
  (cases7_15 ++
  (cases7_16 ++
  (cases7_17 ++
  (cases7_18 ++
  (cases7_19 ++
  (cases7_20 ++
  (cases7_21 ++
  (cases7_22 ++
  (cases7_23 ++
  (cases7_24 ++
  (cases7_25 ++
  (cases7_26 ++
  (cases7_27 ++
  (cases7_28 ++
  (cases7_29 ++
  (cases7_30 ++
  (cases7_31 ++
  (cases7_32 ++
  (cases7_33 ++
  (cases7_34 ++
  (cases7_35 ++
  (cases7_36 ++
  (cases7_37 ++
  (cases7_38 ++
  (cases7_39 ++
  (cases7_40 ++
  (cases7_41 ++
  (cases7_42 ++
  (cases7_43 ++
  (cases7_44 ++
  (cases7_45 ++
  (cases7_46 ++
  (cases7_47 ++
  (cases7_48 ++
  (cases7_49 ++
  (cases7_50))))))))))))))))))))))))))))))))))))))))))))))))))

theorem cases7_ok : ∀ x ∈ cases7, edgeOK 7 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases7_0_ok,
  List.forall_mem_append.2 ⟨cases7_1_ok,
  List.forall_mem_append.2 ⟨cases7_2_ok,
  List.forall_mem_append.2 ⟨cases7_3_ok,
  List.forall_mem_append.2 ⟨cases7_4_ok,
  List.forall_mem_append.2 ⟨cases7_5_ok,
  List.forall_mem_append.2 ⟨cases7_6_ok,
  List.forall_mem_append.2 ⟨cases7_7_ok,
  List.forall_mem_append.2 ⟨cases7_8_ok,
  List.forall_mem_append.2 ⟨cases7_9_ok,
  List.forall_mem_append.2 ⟨cases7_10_ok,
  List.forall_mem_append.2 ⟨cases7_11_ok,
  List.forall_mem_append.2 ⟨cases7_12_ok,
  List.forall_mem_append.2 ⟨cases7_13_ok,
  List.forall_mem_append.2 ⟨cases7_14_ok,
  List.forall_mem_append.2 ⟨cases7_15_ok,
  List.forall_mem_append.2 ⟨cases7_16_ok,
  List.forall_mem_append.2 ⟨cases7_17_ok,
  List.forall_mem_append.2 ⟨cases7_18_ok,
  List.forall_mem_append.2 ⟨cases7_19_ok,
  List.forall_mem_append.2 ⟨cases7_20_ok,
  List.forall_mem_append.2 ⟨cases7_21_ok,
  List.forall_mem_append.2 ⟨cases7_22_ok,
  List.forall_mem_append.2 ⟨cases7_23_ok,
  List.forall_mem_append.2 ⟨cases7_24_ok,
  List.forall_mem_append.2 ⟨cases7_25_ok,
  List.forall_mem_append.2 ⟨cases7_26_ok,
  List.forall_mem_append.2 ⟨cases7_27_ok,
  List.forall_mem_append.2 ⟨cases7_28_ok,
  List.forall_mem_append.2 ⟨cases7_29_ok,
  List.forall_mem_append.2 ⟨cases7_30_ok,
  List.forall_mem_append.2 ⟨cases7_31_ok,
  List.forall_mem_append.2 ⟨cases7_32_ok,
  List.forall_mem_append.2 ⟨cases7_33_ok,
  List.forall_mem_append.2 ⟨cases7_34_ok,
  List.forall_mem_append.2 ⟨cases7_35_ok,
  List.forall_mem_append.2 ⟨cases7_36_ok,
  List.forall_mem_append.2 ⟨cases7_37_ok,
  List.forall_mem_append.2 ⟨cases7_38_ok,
  List.forall_mem_append.2 ⟨cases7_39_ok,
  List.forall_mem_append.2 ⟨cases7_40_ok,
  List.forall_mem_append.2 ⟨cases7_41_ok,
  List.forall_mem_append.2 ⟨cases7_42_ok,
  List.forall_mem_append.2 ⟨cases7_43_ok,
  List.forall_mem_append.2 ⟨cases7_44_ok,
  List.forall_mem_append.2 ⟨cases7_45_ok,
  List.forall_mem_append.2 ⟨cases7_46_ok,
  List.forall_mem_append.2 ⟨cases7_47_ok,
  List.forall_mem_append.2 ⟨cases7_48_ok,
  List.forall_mem_append.2 ⟨cases7_49_ok,
  cases7_50_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem killed0_7 : ∀ B < 7, killed 7 0 (B + 1) = true := by decide +kernel

theorem quadOK3_7_2 : quadOK3 ((2, 1, true) :: cases7) 7 2 = true := by decide +kernel
theorem quadOK3_7_3 : quadOK3 ((2, 1, true) :: cases7) 7 3 = true := by decide +kernel
theorem quadOK3_7_4 : quadOK3 ((2, 1, true) :: cases7) 7 4 = true := by decide +kernel
theorem quadOK3_7_5 : quadOK3 ((2, 1, true) :: cases7) 7 5 = true := by decide +kernel
theorem linOK3_7_1 : linOK3 ((2, 1, true) :: cases7) 7 1 = true := by decide +kernel
theorem linOK3_7_2 : linOK3 ((2, 1, true) :: cases7) 7 2 = true := by decide +kernel
theorem linOK3_7_3 : linOK3 ((2, 1, true) :: cases7) 7 3 = true := by decide +kernel
theorem linOK3_7_4 : linOK3 ((2, 1, true) :: cases7) 7 4 = true := by decide +kernel
theorem threeOK_7 : threeOK ((2, 1, true) :: cases7) 7 = true := by decide +kernel

theorem not_homomesic_len_7 {m : ℕ} (pat : Equiv.Perm (Fin 7)) (adj : Fin (7 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (7 - 1), i.1 + 3 < 7 → adj i = true) ∧
      adj ⟨7 - 3, by omega⟩ = false ∧ adj ⟨7 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (7 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_cases (K := 5) ((2, 1, true) :: cases7) (by omega)
    (by omega) killed0_7 ?_ ?_ threeOK_7 pat adj hadj ?_
  rotate_left 2
  · intro hm h4 x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rintro rfl h2 h3
      exact case7 pat adj h4 h2.symm h3.symm
    · obtain ⟨m', b, y⟩ := x
      rintro rfl rfl rfl hhom
      have h1 := cases7_ok _ hx
      have h2 := edgeOK_false (by norm_num : 2 ≤ 5) hm pat adj h4 hhom
      exact Bool.false_ne_true (h2.symm.trans h1)
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_7_2
    · exact quadOK3_7_3
    · exact quadOK3_7_4
    · exact quadOK3_7_5
  · intro b h1 h2
    interval_cases b
    · exact linOK3_7_1
    · exact linOK3_7_2
    · exact linOK3_7_3
    · exact linOK3_7_4

end LehmerHomomesy
