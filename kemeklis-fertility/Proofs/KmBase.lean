import Proofs.KmShape
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-! A complete list of the short words of large fertility, computed by the kernel. -/

namespace Km

variable {g g' : ℕ → ℕ}

/-- The counts depend only on the comparisons between letters. -/
theorem W_congr : ∀ (n i i' : ℕ),
    (∀ a b, a < n → b < n → (g (i + a) < g (i + b) ↔ g' (i' + a) < g' (i' + b))) →
      W g n i = W g' n i'
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | 2, _, _, _ => rfl
  | k + 3, i, i', h => by
    have h1 := W_congr (k + 2) (i + 1) (i' + 1) fun a b ha hb => by
      have := h (a + 1) (b + 1) (by omega) (by omega)
      rwa [show i + (a + 1) = i + 1 + a by omega, show i + (b + 1) = i + 1 + b by omega,
        show i' + (a + 1) = i' + 1 + a by omega, show i' + (b + 1) = i' + 1 + b by omega] at this
    have h2 := W_congr (k + 2) i i' fun a b ha hb => h a b (by omega) (by omega)
    have c1 : g i < g (i + 1) ↔ g' i' < g' (i' + 1) := h 0 1 (by omega) (by omega)
    have c2 : g (i + 1) < g (i + k + 2) ↔ g' (i' + 1) < g' (i' + k + 2) :=
      h 1 (k + 2) (by omega) (by omega)
    have c3 : g i < g (i + k + 1) ↔ g' i' < g' (i' + k + 1) := h 0 (k + 1) (by omega) (by omega)
    have c4 : g (i + k + 1) < g (i + k + 2) ↔ g' (i' + k + 1) < g' (i' + k + 2) :=
      h (k + 1) (k + 2) (by omega) (by omega)
    have c5 : g (i + k + 1) < g i ↔ g' (i' + k + 1) < g' i' := h (k + 1) 0 (by omega) (by omega)
    have c6 : g i < g (i + k + 2) ↔ g' i' < g' (i' + k + 2) := h 0 (k + 2) (by omega) (by omega)
    have c7 : g (i + k + 1) < g (i + k) ↔ g' (i' + k + 1) < g' (i' + k) :=
      h (k + 1) k (by omega) (by omega)
    have c8 : g (i + k) < g (i + k + 2) ↔ g' (i' + k) < g' (i' + k + 2) :=
      h k (k + 2) (by omega) (by omega)
    rw [W, W, h1, h2]
    simp only [stp, c1, c2, c3, c4, c5, c6, c7, c8]

theorem F_congr {n i i' : ℕ}
    (h : ∀ a b, a < n → b < n → (g (i + a) < g (i + b) ↔ g' (i' + a) < g' (i' + b))) :
    F g n i = F g' n i' := by
  rw [F, F, W_congr n i i' h]

/-! ### Fast evaluation -/

/-- Values for all prefixes of `x :: p1 :: _` of length at least three, given those for the word
without `x`. -/
def go (x p1 : ℕ) :
    ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ × ℕ → List (ℕ × ℕ)
  | q, s, r :: l, c :: cs, prev =>
    let cur := stp x p1 q s r c prev
    cur :: go x p1 s r l cs cur
  | _, _, _, _, _ => []

/-- Values for all prefixes of length at least two. -/
def col : List ℕ → List (ℕ × ℕ)
  | x :: p1 :: l => (0, 1) :: go x p1 x p1 l (col (p1 :: l)) (0, 1)
  | _ => []

/-- Fertility of a word. -/
def fastF (l : List ℕ) : ℕ :=
  let c := (col l).getD (l.length - 2) (0, 1)
  c.1 + c.2

theorem go_spec (g : ℕ → ℕ) :
    ∀ (l : List ℕ) (cs : List (ℕ × ℕ)) (m : ℕ) (prev : ℕ × ℕ),
    (∀ j, j < l.length → l[j]? = some (g (m + 2 + j))) →
    (∀ j, j < l.length → cs[j]? = some (W g (m + 2 + j) 1)) →
    prev = W g (m + 2) 0 →
      ∀ j, j < l.length → (go (g 0) (g 1) (g m) (g (m + 1)) l cs prev)[j]? =
        some (W g (m + 3 + j) 0)
  | [], _, _, _, _, _, _, j, hj => by simp at hj
  | r :: l, [], _, _, _, h2, _, _, _ => by simpa using h2 0 (by simp)
  | r :: l, c :: cs, m, prev, h1, h2, h3, j, hj => by
    have hr : r = g (m + 2) := by simpa using h1 0 (by simp)
    have hc : c = W g (m + 2) 1 := by simpa using h2 0 (by simp)
    have hcur : stp (g 0) (g 1) (g m) (g (m + 1)) r c prev = W g (m + 3) 0 := by
      rw [W, hr, hc, h3]
      simp only [Nat.zero_add]
    simp only [go]
    rw [hcur]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getElem?_cons_succ, hr]
      have := go_spec g l cs (m + 1) (W g (m + 3) 0)
        (fun j hj => by
          have := h1 (j + 1) (by simpa using hj)
          rw [List.getElem?_cons_succ] at this
          rw [this]; congr 2; omega)
        (fun j hj => by
          have := h2 (j + 1) (by simpa using hj)
          rw [List.getElem?_cons_succ] at this
          rw [this]; congr 2; omega)
        rfl j (by simpa using hj)
      rw [show m + 1 + 1 = m + 2 from rfl] at this
      rw [this]; congr 2; omega

theorem col_spec : ∀ (l : List ℕ) (j : ℕ), j + 2 ≤ l.length →
    (col l)[j]? = some (W (fun a => l.getD a 0) (j + 2) 0)
  | [], j, hj => by simp at hj
  | [x], j, hj => by simp at hj
  | x :: p1 :: l, 0, _ => by simp [col, W]
  | x :: p1 :: l, j + 1, hj => by
    rw [col, List.getElem?_cons_succ]
    have := go_spec (fun a => (x :: p1 :: l).getD a 0) l (col (p1 :: l)) 0 (0, 1)
      (fun j hj => by
        have e : 0 + 2 + j = j + 1 + 1 := by omega
        rw [e]
        simp only [List.getD_cons_succ]
        rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj])
      (fun j hj => by
        rw [col_spec (p1 :: l) j (by simp; omega), show 0 + 2 + j = j + 2 by omega]
        congr 1
        apply W_congr
        intro a b _ _
        rw [show 1 + a = a + 1 by omega, show 1 + b = b + 1 by omega, Nat.zero_add, Nat.zero_add]
        simp only [List.getD_cons_succ])
      rfl j (by simp at hj; omega)
    rw [show j + 1 + 2 = 0 + 3 + j by omega]
    exact this

theorem fastF_eq (l : List ℕ) : fastF l = F (fun a => l.getD a 0) l.length 0 := by
  by_cases h : 2 ≤ l.length
  · have h1 := col_spec l (l.length - 2) (by omega)
    rw [show l.length - 2 + 2 = l.length by omega] at h1
    simp only [fastF, List.getD_eq_getElem?_getD, h1, Option.getD_some, F]
  · match l, h with
    | [], _ => rfl
    | [x], _ => rfl
    | x :: y :: l, h => simp at h

/-! ### Ranks -/

/-- Rank of a letter within the window. -/
def rk (g : ℕ → ℕ) (n i b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if g (i + j) < g (i + b) then 1 else 0

/-- The window, with letters replaced by ranks. -/
def rkw (g : ℕ → ℕ) (n i : ℕ) : List ℕ := (List.range n).map (rk g n i)

theorem rk_lt_iff {n i a b : ℕ} (ha : a < n) :
    rk g n i a < rk g n i b ↔ g (i + a) < g (i + b) := by
  constructor
  · intro h
    by_contra hc
    refine absurd h (Finset.sum_le_sum fun j _ => ?_).not_gt
    split_ifs <;> omega
  · intro h
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨a, Finset.mem_range.2 ha, ?_⟩
    · split_ifs <;> omega
    · simp [h]

theorem length_rkw (n i : ℕ) : (rkw g n i).length = n := by simp [rkw]

theorem getD_rkw {n i a : ℕ} (ha : a < n) : (rkw g n i).getD a 0 = rk g n i a := by
  rw [List.getD_eq_getElem _ _ (by simpa [rkw] using ha)]
  simp [rkw]

theorem rkw_iso {n i a b : ℕ} (ha : a < n) (hb : b < n) :
    g (i + a) < g (i + b) ↔ (rkw g n i).getD (0 + a) 0 < (rkw g n i).getD (0 + b) 0 := by
  rw [Nat.zero_add, Nat.zero_add, getD_rkw ha, getD_rkw hb, rk_lt_iff ha]

theorem fastF_rkw (n i : ℕ) : fastF (rkw g n i) = F g n i := by
  rw [fastF_eq, length_rkw]
  exact (F_congr fun a b ha hb => rkw_iso ha hb).symm

/-- Make room for a new letter of rank `v`. -/
def bump (v x : ℕ) : ℕ := if v ≤ x then x + 1 else x

theorem rkw_succ {n i : ℕ} (h : Nd g (n + 1) i) :
    ∃ v < n + 1, rkw g (n + 1) i = v :: (rkw g n (i + 1)).map (bump v) := by
  have hv : rk g (n + 1) i 0 = ∑ j ∈ Finset.range n, if g (i + 1 + j) < g i then 1 else 0 := by
    rw [rk, Finset.sum_range_succ']
    simp only [Nat.add_zero, lt_irrefl, ite_false]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + (j + 1) = i + 1 + j by omega]
  refine ⟨rk g (n + 1) i 0, ?_, ?_⟩
  · rw [hv]
    refine Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans ?_)
    · split_ifs <;> omega
    · simp
  · rw [rkw, List.range_succ_eq_map, List.map_cons, List.map_map, rkw, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have hb : b < n := List.mem_range.1 hb
    have e : rk g (n + 1) i (b + 1) =
        rk g n (i + 1) b + if g i < g (i + 1 + b) then 1 else 0 := by
      rw [rk, Finset.sum_range_succ', rk, Nat.add_zero]
      rw [show i + (b + 1) = i + 1 + b by omega]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j by omega]
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [e, hv, bump]
    by_cases hc : g i < g (i + 1 + b)
    · rw [ite_eq_left hc, ite_eq_left]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    · rw [ite_eq_right hc, ite_eq_right, Nat.add_zero]
      have hne : g i ≠ g (i + 1 + b) := h _ _ le_rfl (by omega) (by omega)
      rw [Nat.not_le]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b, Finset.mem_range.2 hb, ?_⟩
      · split_ifs <;> omega
      · have : g (i + 1 + b) < g i := by omega
        simp [this]

/-! ### Growth -/

/-- Insert a new first letter in all possible ways and keep the words of large fertility. -/
def grow (D n : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  (L.flatMap fun q => (List.range (n + 1)).map fun v => v :: q.map (bump v)).filter
    fun l => decide (2 ^ (n + 1) ≤ 8 * (fastF l + D))

/-- All rank words of length `n` with fertility at least `2 ^ n / 8 - D`. -/
def S (D : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => grow D n (S D n)

theorem S_succ (D n : ℕ) : S D (n + 1) = grow D n (S D n) := rfl

theorem good_tail {D n i : ℕ} (h : 2 ^ (n + 1) ≤ 8 * (F g (n + 1) i + D)) :
    2 ^ n ≤ 8 * (F g n (i + 1) + D) := by
  match n, h with
  | 0, _ => simp only [F, W]; omega
  | 1, _ => simp only [F, W]; omega
  | 2, _ => simp only [F, W]; omega
  | k + 3, h =>
    have e : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; omega
    have e' : 2 ^ (k + 3 + 1) = 16 * 2 ^ k := by rw [pow_succ, e]; omega
    rw [e'] at h
    rw [e]
    by_cases hi : Inc g (k + 3) i
    · have ht : 2 ^ k ≤ F g (k + 3) (i + 1) := by
        by_cases hr : g (i + 1 + k + 1) < g (i + 1 + k + 2)
        · have h2 : Inc g (k + 3) (i + 1) :=
            Inc.snoc (n := k + 1) hi.tail (by
              rw [show i + 1 + (k + 1) = i + 1 + k + 1 by omega]; exact hr)
          rw [F_inc h2, pow_succ]; omega
        · rw [F_drop hi.tail hr]
      omega
    · have h1 := F_le_of_not_inc k i hi
      have h2 : F g (k + 3 + 1) i ≤ F g (k + 3) (i + 1) + F g (k + 3) i := F_le (k + 1) i
      omega

theorem mem_S (D : ℕ) :
    ∀ (n i : ℕ), Nd g n i → 2 ^ n ≤ 8 * (F g n i + D) → rkw g n i ∈ S D n
  | 0, _, _, _ => by simp [S, rkw]
  | n + 1, i, hn, h => by
    have h1 := mem_S D n (i + 1) (fun a b x y z => hn a b (by omega) y (by omega)) (good_tail h)
    obtain ⟨v, hv, e⟩ := rkw_succ hn
    rw [S, grow, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [e, List.mem_flatMap]
      exact ⟨_, h1, List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩⟩
    · rw [fastF_rkw]
      exact decide_eq_true h

/-- Boolean test for increasing windows. -/
def incB (g : ℕ → ℕ) (n i : ℕ) : Bool :=
  (List.range (n - 1)).all fun j => decide (g (i + j) < g (i + j + 1))

theorem incB_iff {n i : ℕ} : incB g n i = true ↔ Inc g n i := by
  simp only [incB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h j h1 h2
    have := h (j - i) (by omega)
    rwa [show i + (j - i) = j by omega] at this
  · intro h j hj
    exact h _ (by omega) (by omega)

instance (g : ℕ → ℕ) (n i : ℕ) : Decidable (Inc g n i) := decidable_of_iff _ incB_iff

/-- The conclusion of `Cl` for a word of length ten. -/
def chk (l : List ℕ) : Bool :=
  let g := fun a => l.getD a 0
  incB g 10 0 || (decide (128 ≠ fastF l + 5) && (incB g 9 1 || incB g 9 0 ||
    (decide (g 0 < g 1 ∧ g 0 < g 8 ∧ g 1 < g 9 ∧ g 8 < g 9 ∧
      ¬ (g 8 < g 7 ∧ g 7 < g 9)) &&
      ((incB g 8 0 && decide (¬ g 7 < g 8)) ||
        (incB g 7 0 && decide (g 5 < g 7 ∧ g 7 < g 8 ∧ g 8 < g 6))))))

end Km
