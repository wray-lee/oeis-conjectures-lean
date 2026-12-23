import Proofs.LehmerEdge_Length
import Proofs.LehmerEdge_K5Orbit

/-!
Length 5: the finite test for all masks but `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

def cases5_0 : List (ℕ × ℕ × Bool) := [
  (1, 1, false), (1, 3, false), (2, 1, false), (2, 1, true), (2, 2, true), (3, 1, false), (3, 1,
  true), (3, 2, false), (3, 3, false), (3, 3, true), (4, 1, false), (4, 2, false), (4, 2, true),
  (4, 3, false)]

theorem cases5_0_ok : ∀ x ∈ cases5_0, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_1 : List (ℕ × ℕ × Bool) := [
  (4, 3, true), (5, 1, false), (6, 1, false), (6, 1, true), (6, 2, false), (6, 2, true), (6, 3,
  false), (6, 3, true), (7, 1, false), (7, 2, false), (7, 2, true), (7, 3, false), (7, 3, true)]

theorem cases5_1_ok : ∀ x ∈ cases5_1, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_2 : List (ℕ × ℕ × Bool) := [
  (8, 1, false), (9, 1, false), (9, 3, false), (9, 3, true), (10, 1, false), (11, 1, false),
  (12, 1, false), (12, 2, false), (12, 2, true), (12, 3, false), (12, 3, true), (13, 1, false),
  (14, 1, false), (14, 2, false), (14, 2, true), (14, 3, false)]

theorem cases5_2_ok : ∀ x ∈ cases5_2, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_3 : List (ℕ × ℕ × Bool) := [
  (14, 3, true), (15, 1, false), (16, 1, false), (17, 1, false), (18, 1, false), (18, 3, false),
  (18, 3, true), (19, 1, false), (20, 1, false), (21, 1, false), (21, 2, false), (21, 2, true),
  (21, 3, false), (21, 3, true), (22, 1, false), (23, 1, false), (24, 1, false), (25, 1, false),
  (26, 1, false), (27, 1, false), (28, 1, false), (28, 3, false)]

theorem cases5_3_ok : ∀ x ∈ cases5_3, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_4 : List (ℕ × ℕ × Bool) := [
  (28, 3, true), (29, 1, false), (30, 1, false), (31, 1, false), (32, 1, false), (33, 1, false),
  (34, 1, false), (35, 1, false), (36, 1, false), (36, 3, false), (36, 3, true), (37, 1, false),
  (38, 1, false), (39, 1, false), (40, 1, false), (41, 1, false), (42, 1, false), (42, 2,
  false), (42, 2, true), (42, 3, false)]

theorem cases5_4_ok : ∀ x ∈ cases5_4, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_5 : List (ℕ × ℕ × Bool) := [
  (42, 3, true), (43, 1, false), (44, 1, false), (45, 1, false), (46, 1, false), (47, 1, false),
  (48, 1, false), (49, 1, false), (50, 1, false), (51, 1, false), (52, 1, false), (53, 1,
  false), (54, 1, false), (55, 1, false), (56, 1, false), (57, 1, false), (58, 1, false), (59,
  1, false), (60, 1, false), (61, 1, false), (62, 1, false), (63, 1, false), (63, 3, false),
  (63, 3, true), (64, 1, false), (65, 1, false), (66, 1, false), (67, 1, false), (68, 1, false),
  (69, 1, false), (70, 1, false), (71, 1, false), (72, 1, false), (73, 1, false), (74, 1,
  false), (75, 1, false), (76, 1, false), (77, 1, false), (78, 1, false), (79, 1, false), (80,
  1, false), (81, 1, false), (82, 1, false), (83, 1, false)]

theorem cases5_5_ok : ∀ x ∈ cases5_5, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5_6 : List (ℕ × ℕ × Bool) := [
  (84, 1, false), (85, 1, false), (126, 3, false), (126, 3, true)]

theorem cases5_6_ok : ∀ x ∈ cases5_6, edgeOK 5 x.1 x.2.2 x.2.1 = true := by
  decide +kernel

def cases5 : List (ℕ × ℕ × Bool) :=
  cases5_0 ++
  (cases5_1 ++
  (cases5_2 ++
  (cases5_3 ++
  (cases5_4 ++
  (cases5_5 ++
  (cases5_6))))))

theorem cases5_ok : ∀ x ∈ cases5, edgeOK 5 x.1 x.2.2 x.2.1 = true :=
  List.forall_mem_append.2 ⟨cases5_0_ok,
  List.forall_mem_append.2 ⟨cases5_1_ok,
  List.forall_mem_append.2 ⟨cases5_2_ok,
  List.forall_mem_append.2 ⟨cases5_3_ok,
  List.forall_mem_append.2 ⟨cases5_4_ok,
  List.forall_mem_append.2 ⟨cases5_5_ok,
  cases5_6_ok⟩⟩⟩⟩⟩⟩

theorem killed0_5 : ∀ B < 5, killed 5 0 (B + 1) = true := by decide +kernel

theorem quadOK3_5_2 : quadOK3 ((1, 2, true) :: (3, 2, true) :: cases5) 5 2 = true := by decide +kernel
theorem quadOK3_5_3 : quadOK3 ((1, 2, true) :: (3, 2, true) :: cases5) 5 3 = true := by decide +kernel
theorem linOK3_5_1 : linOK3 ((1, 2, true) :: (3, 2, true) :: cases5) 5 1 = true := by decide +kernel
theorem linOK3_5_2 : linOK3 ((1, 2, true) :: (3, 2, true) :: cases5) 5 2 = true := by decide +kernel
theorem threeOK_5 : threeOK ((1, 2, true) :: (3, 2, true) :: cases5) 5 = true := by decide +kernel

/-- The two cases where the window sums leave concrete patterns. -/
def exc5 (m : ℕ) (B : List Bool) (V W : List ℕ) : Bool :=
  allB 3 [] fun bs => allV 5 5 [] fun vs =>
    !(Nat.beq (zb bs 3) 2) || !(edgeZ 5 0 (5 + m) m (bs.take 0) 2 true
        (if vs.getD 4 0 < vs.getD 3 0 then -1 else 1) (vs.getD 4 0) vs == 0) ||
      !(edgeZ 5 2 (3 + m) m (bs.take 2) 2 true
        (if vs.getD 4 0 < vs.getD 3 0 then -1 else 1) (vs.getD 4 0) vs == 0) ||
      (bs == B && (vs == V || vs == W))

theorem exc5_apply {m : ℕ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {B : List Bool} {V W : List ℕ}
    (hB : B.length = 3) (h : exc5 m B V W = true) (pat : Equiv.Perm (Fin (3 + 2)))
    (adj : Fin (3 + 2 - 1) → Bool) (hz : zc (maskOf adj) 3 = 2) (hy : maskOf adj 3 = true)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin (3 + 2 + m)) => (occGen pat adj σ : ℤ))) :
    (∀ i < 3, maskOf adj i = B.getD i false) ∧
      ((∀ i < 5, letter pat i = V.getD i 0) ∨ ∀ i < 5, letter pat i = W.getD i 0) := by
  obtain ⟨hlt, hinj⟩ := letter_facts (by norm_num : 2 ≤ 3) pat
  obtain ⟨bs, h1, h2, h3⟩ := allB_apply (m := maskOf adj) 3 [] h (by simp)
  obtain ⟨vs, h5, h6, h7⟩ := allV_apply hlt hinj 5 [] (by simp) h1 (by simp)
  rw [List.length_nil, zero_add] at h2 h6
  have he : (if vs.getD 4 0 < vs.getD 3 0 then (-1 : ℤ) else 1) =
      sg (letter pat (3 + 1) < letter pat 3) := by
    rw [h7 4 (by omega), h7 3 (by omega)]
    split_ifs with hc
    · exact (sg_pos hc).symm
    · exact (sg_neg hc).symm
  have hb : zb bs 3 = 2 := by rw [zb_eq bs (maskOf adj) 3 (by omega) h3, hz]
  have hu : vs.getD 4 0 = letter pat (3 + 1) := h7 4 (by omega)
  have key : ∀ p D : ℕ, p ≤ 3 → 3 + 2 + m = p + D → 4 ≤ D → Even D →
      edgeZ 5 p D m (bs.take p) 2 true
        (if vs.getD 4 0 < vs.getD 3 0 then -1 else 1) (vs.getD 4 0) vs = 0 := by
    intro p D hp hn hD hE
    have := edgeZ_eq_zero hE hD (by norm_num : 2 ≤ 3) hn rfl hm hp pat adj hhom (bs.take p) vs
      (by rw [List.length_take]; omega) (fun i hi => by
        rw [← h3 i (by omega), List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_take])
      fun i hi => h7 i (by omega)
    rw [hz, hy] at this
    rw [he, hu]
    exact this
  have k0 := key 0 (5 + m) (by omega) (by omega) (by omega) (Nat.even_iff.2 (by omega))
  have k2 := key 2 (3 + m) (by omega) (by omega) (by omega) (Nat.even_iff.2 (by omega))
  rw [k0, k2, hb] at h5
  have h8 : (bs == B && (vs == V || vs == W)) = true := h5
  rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h8
  obtain ⟨rfl, h8⟩ := h8
  refine ⟨fun i hi => (h3 i (by omega)).symm, ?_⟩
  rcases h8 with rfl | rfl
  · exact Or.inl fun i hi => (h7 i (by omega)).symm
  · exact Or.inr fun i hi => (h7 i (by omega)).symm

theorem exc5_1 : exc5 1 [true, false, false] [1, 3, 4, 0, 2] [3, 1, 0, 4, 2] = true := by
  decide +kernel

theorem exc5_3 : exc5 3 [false, true, false] [1, 2, 3, 4, 0] [3, 2, 1, 0, 4] = true := by
  decide +kernel

theorem adj_eq {adj : Fin (3 + 2 - 1) → Bool} {B : List Bool} {M : Fin (5 - 1) → Bool}
    (h : ∀ i < 3, maskOf adj i = B.getD i false) (hy : maskOf adj 3 = true)
    (hM : ∀ i : Fin (5 - 1), M i = if i.1 < 3 then B.getD i.1 false else true) : adj = M := by
  funext i
  have h1 := maskOf_apply adj (show i.1 < 3 + 2 - 1 from i.2)
  rw [hM i]
  split_ifs with hi
  · rw [← h i.1 hi, h1]
  · exact h1.symm.trans ((congrArg (maskOf adj) (show i.1 = 3 by omega)).trans hy)

theorem pat_vals {pat : Equiv.Perm (Fin (3 + 2))} {V : List ℕ}
    (h : ∀ i < 5, letter pat i = V.getD i 0) (i : Fin 5) : (pat i).1 = V.getD i.1 0 := by
  rw [← h i.1 i.2]
  exact (letter_eq pat i.2).symm

theorem case5_1 (pat : Equiv.Perm (Fin (3 + 2))) (adj : Fin (3 + 2 - 1) → Bool)
    (hz : zc (maskOf adj) 3 = 2) (hy : maskOf adj 3 = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (3 + 2 + 1)) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  obtain ⟨h1, h2⟩ := exc5_apply le_rfl rfl rfl exc5_1 pat adj hz hy hhom
  obtain rfl := adj_eq (M := mask1001) h1 hy (by decide)
  rcases h2 with h2 | h2
  · exact except5_a pat (pat_vals h2) hhom
  · exact except5_b pat (pat_vals h2) hhom

theorem case5_3 (pat : Equiv.Perm (Fin (3 + 2))) (adj : Fin (3 + 2 - 1) → Bool)
    (hz : zc (maskOf adj) 3 = 2) (hy : maskOf adj 3 = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (3 + 2 + 3)) => (occGen pat adj σ : ℤ)) := by
  intro hhom
  obtain ⟨h1, h2⟩ := exc5_apply (by norm_num) rfl rfl exc5_3 pat adj hz hy hhom
  obtain rfl := adj_eq (M := mask0101) h1 hy (by decide)
  rcases h2 with h2 | h2
  · exact except5_c pat (pat_vals h2) hhom
  · exact except5_d pat (pat_vals h2) hhom

theorem not_homomesic_len_5 {m : ℕ} (pat : Equiv.Perm (Fin 5)) (adj : Fin (5 - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (5 - 1), i.1 + 3 < 5 → adj i = true) ∧
      adj ⟨5 - 3, by omega⟩ = false ∧ adj ⟨5 - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (5 + m)) => (occGen pat adj σ : ℤ)) := by
  refine not_homomesic_of_cases (K := 3) ((1, 2, true) :: (3, 2, true) :: cases5) (by omega)
    (by omega) killed0_5 ?_ ?_ threeOK_5 pat adj hadj ?_
  rotate_left 2
  · intro hm h4 x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rintro rfl h2 h3
      exact case5_1 pat adj h2.symm h3.symm
    rcases List.mem_cons.1 hx with rfl | hx
    · rintro rfl h2 h3
      exact case5_3 pat adj h2.symm h3.symm
    · obtain ⟨m', b, y⟩ := x
      rintro rfl rfl rfl hhom
      have h1 := cases5_ok _ hx
      have h2 := edgeOK_false (by norm_num : 2 ≤ 3) hm pat adj h4 hhom
      exact Bool.false_ne_true (h2.symm.trans h1)
  · intro b h1 h2
    interval_cases b
    · exact quadOK3_5_2
    · exact quadOK3_5_3
  · intro b h1 h2
    interval_cases b
    · exact linOK3_5_1
    · exact linOK3_5_2

end LehmerHomomesy
