import Proofs.HesitatingWalk
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hesitating walks in the octant with marked steps ending on the diagonal

For all `n`, `i`, `m` the hesitating walks of length `2 n` in the octant from the origin to `(i, 0)`
with `m` marked steps ending on the diagonal are equinumerous with those from the origin to `(m, 0)`
with `i` marked steps.  This is Conjecture 25 of S. Burrill, J. Courtiel, É. Fusy, S. Melczer and
M. Mishna (arXiv:1506.03544).  Both numbers are equal to the number of hesitating walks of length
`2 n` in the octant that end at one of the points `(i + m - b, b)`, `0 ≤ b ≤ min i m`.
-/

namespace Hesitating

open Finset

/-! ### Sums of coefficients -/

/-- The sum of `f` over `m + 1` consecutive points of an antidiagonal. -/
def G (f : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) : ℤ := ∑ b ∈ range (m + 1), f (x + m - b) (y + b)

/-- The number of walks with `m` marked steps in terms of the reflection sum `f`. -/
def H (f : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0 => f
  | m + 1 => fun x y => G f (m + 1) x y + H f m (x + 1) (y - 1)

/-- The value for one mark less. -/
def Hp (f : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0 => fun _ _ => 0
  | m + 1 => H f m

theorem H_eq (f : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) :
    H f m x y = G f m x y + Hp f m (x + 1) (y - 1) := by
  cases m with
  | zero => simp [H, Hp, G]
  | succ m => rfl

theorem G_T (f : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) : G (T f) m x y = T (G f m) x y := by
  simp only [G, T, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring_nf

theorem H_T (f : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) : H (T f) m x y = T (H f m) x y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    simp only [H]
    rw [G_T, ih]
    simp only [T, H]
    ring_nf

theorem H_sum (f : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) :
    H f m x y = ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1 - a), f (x + m - b) (y - a + b) := by
  induction m generalizing x y with
  | zero => simp [H]
  | succ m ih =>
    rw [sum_range_succ']
    change G f (m + 1) x y + H f m (x + 1) (y - 1) = _
    rw [ih, add_comm]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      rw [show m + 1 + 1 - (a + 1) = m + 1 - a by omega]
      refine sum_congr rfl fun b _ => ?_
      push_cast
      ring_nf
    · simp [G]

/-- The antisymmetry of the octant sum under the reflection in `y = -1`. -/
theorem oct_anti' (n : ℕ) (x y : ℤ) : oct (c n) (x + y + 1) (-y - 2) = -oct (c n) x y := by
  have e : ∀ i j, c n i j = c n (i + j) (-j) := c_refl n
  simp only [oct]
  rw [e (x + y + 1), e (x + y + 1 + 1), e (x + y + 1 + 3), e (x + y + 1 + 4), e (x + y + 1 + 5),
    e (x + y + 1 + 5), e (x + y + 1 + 4), e (x + y + 1 + 3), e (x + y + 1 + 1), e (x + y + 1),
    e (x + y + 1 - 1), e (x + y + 1 - 1)]
  ring_nf

theorem H_bottom (n m : ℕ) (x : ℤ) : H (oct (c n)) m x (-1) = 0 := by
  have h : H (oct (c n)) m x (-1) = -H (oct (c n)) m x (-1) := by
    rw [H_sum, ← sum_neg_distrib]
    simp only [← sum_neg_distrib]
    rw [sum_comm' (s' := fun b => range (m + 1 - b)) (t' := range (m + 1))
      (by intro a b; simp only [mem_range]; omega)]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← oct_anti']
    ring_nf
  omega

theorem G_anti (n m : ℕ) (x y : ℤ) : G (oct (c n)) m (y - 1) (x + 1) = -G (oct (c n)) m x y := by
  rw [G, G, ← sum_neg_distrib, ← sum_range_reflect]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [← oct_anti, show m + 1 - 1 - b = m - b by omega, Nat.cast_sub (by omega)]
  ring_nf

theorem H_diag (n m : ℕ) (y : ℤ) :
    H (oct (c n)) m y (y + 1) = Hp (oct (c n)) m (y + 1) y := by
  have h := G_anti n m y (y + 1)
  rw [add_sub_cancel_right] at h
  rw [H_eq, add_sub_cancel_right]
  omega

theorem H_diag' (n m : ℕ) (x : ℤ) :
    H (oct (c n)) m (x - 1) (x + 1) =
      Hp (oct (c n)) m (x + 1) (x - 1) + Hp (oct (c n)) m x x - H (oct (c n)) m x x := by
  have h := G_anti n m x x
  rw [H_eq _ _ (x - 1), H_eq _ _ x x, h, add_sub_cancel_right, sub_add_cancel]
  ring

theorem oct_zero (u v : ℤ) (h1 : 0 ≤ u) (h2 : -u ≤ v) :
    oct (c 0) u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  simp only [oct, c]
  rw [if_neg (show ¬(u + 1 = 0 ∧ v - 1 = 0) by omega),
    if_neg (show ¬(u + 3 = 0 ∧ v - 2 = 0) by omega),
    if_neg (show ¬(u + 4 = 0 ∧ v - 2 = 0) by omega),
    if_neg (show ¬(u + 5 = 0 ∧ v - 1 = 0) by omega),
    if_neg (show ¬(u + 5 = 0 ∧ v = 0) by omega),
    if_neg (show ¬(u + 4 = 0 ∧ v + 2 = 0) by omega),
    if_neg (show ¬(u + 3 = 0 ∧ v + 3 = 0) by omega),
    if_neg (show ¬(u + 1 = 0 ∧ v + 4 = 0) by omega),
    if_neg (show ¬(u = 0 ∧ v + 4 = 0) by omega),
    if_neg (show ¬(u - 1 = 0 ∧ v + 3 = 0) by omega),
    if_neg (show ¬(u - 1 = 0 ∧ v + 2 = 0) by omega)]
  split_ifs <;> simp

theorem H_zero (m : ℕ) (x y : ℤ) (h1 : 0 ≤ y) (h2 : y ≤ x) :
    H (oct (c 0)) m x y = if m = 0 ∧ x = 0 ∧ y = 0 then 1 else 0 := by
  cases m with
  | zero => simp only [H, true_and]; exact oct_zero x y (by omega) (by omega)
  | succ m =>
    rw [H_sum, if_neg (by omega)]
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    rw [mem_range] at ha hb
    rw [oct_zero _ _ (by push_cast; omega) (by push_cast; omega), if_neg (by push_cast; omega)]

/-- On the axis only one sum remains. -/
theorem H_axis (n m : ℕ) (x : ℤ) : H (oct (c n)) m x 0 = G (oct (c n)) m x 0 := by
  rw [H_eq]
  cases m with
  | zero => simp [Hp]
  | succ m => rw [Hp, zero_sub, H_bottom, add_zero]

/-- The terms above the diagonal cancel. -/
theorem G_tail (n i m : ℕ) (h : m ≤ i) :
    ∑ b ∈ range (i + 1), oct (c n) (i + m - b) b = ∑ b ∈ range (m + 1), oct (c n) (i + m - b) b := by
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ i + 1 by omega), add_eq_left]
  have h' : ∑ b ∈ Ico (m + 1) (i + 1), oct (c n) (i + m - b) b =
      -∑ b ∈ Ico (m + 1) (i + 1), oct (c n) (i + m - b) b := by
    rw [← sum_neg_distrib]
    refine sum_bij' (fun b _ => i + m + 1 - b) (fun b _ => i + m + 1 - b) ?_ ?_ ?_ ?_ ?_
    · intro b hb; rw [mem_Ico] at *; omega
    · intro b hb; rw [mem_Ico] at *; omega
    · intro b hb; rw [mem_Ico] at hb; omega
    · intro b hb; rw [mem_Ico] at hb; omega
    · intro b hb
      rw [mem_Ico] at hb
      rw [← oct_anti, Nat.cast_sub (by omega)]
      push_cast
      ring_nf
  omega

theorem H_formula (n i m : ℕ) :
    H (oct (c n)) m i 0 = ∑ b ∈ range (min i m + 1), oct (c n) (i + m - b) b := by
  rw [H_axis, G]
  simp only [zero_add]
  rcases le_total i m with h | h
  · rw [min_eq_left h]
    have := G_tail n m i h
    simp only [add_comm (m : ℤ) (i : ℤ)] at this
    exact this
  · rw [min_eq_right h]

/-! ### Marked walks -/

/-- The single steps of a walk, including the zero steps. -/
def steps (w : List Pair) : List (ℤ × ℤ) := w.flatMap fun s => [s.fst, s.snd]

/-- The positions of the nonzero steps that end on the diagonal `x = y`. -/
def contacts (w : List Pair) : Finset ℕ :=
  {k ∈ range (steps w).length | (steps w).getD k 0 ≠ 0 ∧
    ((steps w).take (k + 1)).sum.1 = ((steps w).take (k + 1)).sum.2}

theorem steps_snoc (w : List Pair) (s : Pair) : steps (w ++ [s]) = steps w ++ [s.fst, s.snd] := by
  simp [steps]

theorem steps_sum (w : List Pair) : (steps w).sum = pos w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w s ih => rw [steps_snoc, pos_snoc, List.sum_append, ih]; simp [add_assoc]

/-- The last pair of a walk ending at `p` contains a step ending on the diagonal. -/
def Contact (s : Pair) (p : ℤ × ℤ) : Prop :=
  (s.fst ≠ 0 ∧ (p - s.snd).1 = (p - s.snd).2) ∨ (s.snd ≠ 0 ∧ p.1 = p.2)

open Classical in
theorem card_contacts (w : List Pair) (s : Pair) (p : ℤ × ℤ) (h : pos w + s.fst + s.snd = p) :
    #(contacts (w ++ [s])) = #(contacts w) + if Contact s p then 1 else 0 := by
  subst h
  have h0 : #(contacts (w ++ [s])) = #(contacts w) +
      (if s.fst ≠ 0 ∧ (pos w + s.fst).1 = (pos w + s.fst).2 then 1 else 0) +
      if s.snd ≠ 0 ∧ (pos w + s.fst + s.snd).1 = (pos w + s.fst + s.snd).2 then 1 else 0 := by
    have e : ∀ k ∈ range (steps w).length,
        (((steps w ++ [s.fst, s.snd]).getD k 0 ≠ 0 ∧
          ((steps w ++ [s.fst, s.snd]).take (k + 1)).sum.1 =
            ((steps w ++ [s.fst, s.snd]).take (k + 1)).sum.2) ↔
        ((steps w).getD k 0 ≠ 0 ∧
          ((steps w).take (k + 1)).sum.1 = ((steps w).take (k + 1)).sum.2)) := by
      intro k hk
      rw [mem_range] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD,
        List.take_append_of_le_length (by omega)]
    rw [contacts, steps_snoc, List.length_append, show [s.fst, s.snd].length = 2 from rfl,
      card_filter, sum_range_succ, sum_range_succ, ← card_filter, filter_congr e, ← contacts]
    have t1 : (steps w ++ [s.fst, s.snd]).take ((steps w).length + 1) = steps w ++ [s.fst] := by
      rw [List.take_length_add_append]; rfl
    have t2 : (steps w ++ [s.fst, s.snd]).take ((steps w).length + 1 + 1) =
        steps w ++ [s.fst, s.snd] := by
      rw [add_assoc, List.take_length_add_append]; rfl
    have t3 : (steps w ++ [s.fst, s.snd]).getD (steps w).length 0 = s.fst := by simp
    have t4 : (steps w ++ [s.fst, s.snd]).getD ((steps w).length + 1) 0 = s.snd := by simp
    have t5 : (steps w ++ [s.fst]).sum = pos w + s.fst := by
      rw [List.sum_append, steps_sum]; simp
    have t6 : (steps w ++ [s.fst, s.snd]).sum = pos w + s.fst + s.snd := by
      rw [List.sum_append, steps_sum]; simp [add_assoc]
    rw [t1, t2, t3, t4, t5, t6]
  rw [h0, add_assoc]
  congr 1
  simp only [Contact, add_sub_cancel_right]
  rcases s with (_ | _) | (_ | _) | ⟨_ | _, _ | _⟩ <;>
    simp only [Pair.fst, Pair.snd, unit, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_zero, Prod.snd_zero, ne_eq, Prod.mk_eq_zero, neg_eq_zero, Prod.neg_mk] <;>
    split_ifs <;> simp_all <;> omega

open Classical in
/-- The number of walks with `n` pairs in the octant that end at `p`, with `m` marked steps ending on
the diagonal. -/
noncomputable def K (n m : ℕ) (p : ℤ × ℤ) : ℕ :=
  ∑ w ∈ lists n with Stays Octant w ∧ pos w = p, (#(contacts w)).choose m

/-- The value for one mark less. -/
noncomputable def Kp (n : ℕ) : ℕ → ℤ × ℤ → ℕ
  | 0 => fun _ => 0
  | m + 1 => K n m

theorem K_zero_marks (n : ℕ) (p : ℤ × ℤ) : K n 0 p = cnt Octant n p := by
  simp [K, cnt]

theorem K_outside (n m : ℕ) (p : ℤ × ℤ) (hp : ¬Octant p) : K n m p = 0 := by
  classical
  have h := cnt_outside Octant ⟨le_rfl, le_rfl⟩ n p hp
  rw [cnt, card_eq_zero] at h
  rw [K, h, sum_empty]

open Classical in
theorem K_succ (n m : ℕ) (p : ℤ × ℤ) (hp : Octant p) :
    K (n + 1) m p = ∑ s : Pair, if Octant (p - s.snd) then
      K n m (p - s.snd - s.fst) + if Contact s p then Kp n m (p - s.snd - s.fst) else 0 else 0 := by
  rw [K, lists, filter_biUnion, sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [filter_image, sum_image (List.append_left_injective [s]).injOn]
    split_ifs with h h'
    all_goals
      have e : ∀ w ∈ lists n, (Stays Octant (w ++ [s]) ∧ pos (w ++ [s]) = p ↔
          Octant (p - s.snd) ∧ Stays Octant w ∧ pos w = p - s.snd - s.fst) := by
        intro w _
        rw [stays_snoc, pos_snoc]
        constructor
        · rintro ⟨⟨h1, h3, -⟩, h2⟩
          have h4 : p - s.snd = pos w + s.fst := by rw [← h2]; abel
          exact ⟨by rwa [h4], h1, by rw [h4]; abel⟩
        · rintro ⟨h0, h1, h2⟩
          have h3 : pos w + s.fst = p - s.snd := by rw [h2]; abel
          exact ⟨⟨h1, by rwa [h3], by rw [h3]; simpa using hp⟩, by rw [h3]; abel⟩
      rw [filter_congr e]
    · simp only [h, true_and]
      cases m with
      | zero => simp [K, Kp]
      | succ m =>
        rw [K, Kp, K, ← sum_add_distrib]
        refine sum_congr rfl fun w hw => ?_
        rw [mem_filter] at hw
        rw [card_contacts w s p (by rw [hw.2.2]; abel), if_pos h', Nat.choose_succ_succ', add_comm]
    · simp only [h, true_and, add_zero]
      rw [K]
      refine sum_congr rfl fun w hw => ?_
      rw [mem_filter] at hw
      rw [card_contacts w s p (by rw [hw.2.2]; abel), if_neg h', add_zero]
    · simp [h]
  · intro s _ t _ hst
    simp only [Function.onFun, disjoint_left, mem_filter, mem_image]
    rintro _ ⟨⟨u, _, rfl⟩, _⟩ ⟨⟨v, _, h⟩, _⟩
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact hst this.symm

/-- The number of marked walks in terms of the reflection sums. -/
theorem K_eq (n m : ℕ) (x y : ℤ) (h1 : 0 ≤ y) (h2 : y ≤ x) :
    (K n m (x, y) : ℤ) = H (oct (c n)) m x y := by
  classical
  induction n generalizing m x y with
  | zero =>
    rw [H_zero m x y h1 h2]
    have h : Stays Octant [] := fun u s h => by simp at h
    have h' : pos [] = 0 := rfl
    have h'' : contacts [] = ∅ := rfl
    simp only [K, lists, filter_singleton, h, h', true_and]
    by_cases hp : (0 : ℤ × ℤ) = (x, y)
    · have hx : x = 0 := (congrArg Prod.fst hp).symm
      have hy : y = 0 := (congrArg Prod.snd hp).symm
      rw [if_pos hp, sum_singleton, h'', card_empty]
      cases m <;> simp [hx, hy]
    · rw [if_neg hp, sum_empty, if_neg]
      · rfl
      · rintro ⟨-, rfl, rfl⟩; exact hp rfl
  | succ n ih =>
    have key : ∀ m, ∀ u v : ℤ, -1 ≤ v → v ≤ u →
        (K n m (u, v) : ℤ) = H (oct (c n)) m u v := by
      intro m u v hv hu
      by_cases hR : 0 ≤ v
      · exact ih m u v hR hu
      · obtain rfl : v = -1 := by omega
        rw [K_outside n m _ (fun h => hR h.1), H_bottom]; rfl
    have keyp : ∀ u v : ℤ, -1 ≤ v → v ≤ u →
        (Kp n m (u, v) : ℤ) = Hp (oct (c n)) m u v := by
      intro u v hv hu
      cases m with
      | zero => rfl
      | succ m => exact key m u v hv hu
    rw [K_succ n m (x, y) ⟨h1, h2⟩]
    push_cast
    rw [sum_pair]
    simp only [Contact, Pair.fst, Pair.snd, unit, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add,
      Prod.mk_add_mk, add_zero, add_sub_cancel_right, ne_eq, Prod.mk_eq_zero, neg_eq_zero,
      Prod.neg_mk, Octant, one_ne_zero, and_true, true_and, not_true, not_false_eq_true, false_and,
      false_or, or_false, and_false]
    rw [show oct (c (n + 1)) = T (oct (c n)) from funext₂ (oct_T _), H_T, T]
    have t1 : y ≤ x + 1 := by omega
    have t2 : 0 ≤ y + 1 := by omega
    have a2 := key m x (y - 1) (by omega) (by omega)
    have a3 := key m (x + 1) y (by omega) (by omega)
    have a5 := key m x y (by omega) h2
    have a7 := key m (x + 1) (y - 1) (by omega) (by omega)
    have b1 := H_diag n m y
    rcases eq_or_lt_of_le h2 with h | h
    · subst h
      have b2 := keyp y (y - 1) (by omega) (by omega)
      have b3 := keyp (y + 1) y (by omega) (by omega)
      have b5 := keyp y y (by omega) le_rfl
      have b7 := keyp (y + 1) (y - 1) (by omega) (by omega)
      have e1 := H_diag n m (y - 1)
      have e2 := H_diag' n m y
      rw [sub_add_cancel] at e1
      have o1 := K_outside n m (y - 1, y) (fun h => by have := h.2; simp only at this; omega)
      have o2 : Kp n m (y - 1, y) = 0 := by
        cases m with
        | zero => rfl
        | succ m => exact K_outside n m _ (fun h => by have := h.2; simp only at this; omega)
      have t3 : ¬y + 1 ≤ y := by omega
      have t4 : ¬y + 1 = y := by omega
      simp only [h1, le_refl, t1, t2, t3, t4, and_true, and_false, if_true, if_false, or_true,
        o1, o2, a2, a3, a5, a7, b2, b3, b5, b7, e1, e2, b1]
      push_cast
      ring
    · have t3 : y + 1 ≤ x := by omega
      have t4 : ¬x + 1 = y := by omega
      have t5 : ¬x = y := by omega
      have a4 := key m x (y + 1) (by omega) (by omega)
      have a1 := key m (x - 1) y (by omega) (by omega)
      rcases eq_or_lt_of_le t3 with h' | h'
      · subst h'
        have b5 := keyp (y + 1) y (by omega) (by omega)
        rw [add_sub_cancel_right] at a1
        have o1 := K_outside n m (y, y + 1) (fun h => by have := h.2; simp only at this; omega)
        have o2 : Kp n m (y, y + 1) = 0 := by
          cases m with
          | zero => rfl
          | succ m => exact K_outside n m _ (fun h => by have := h.2; simp only at this; omega)
        simp only [h1, h2, le_refl, t1, t2, t4, t5, and_true, if_true, if_false, or_false,
          add_sub_cancel_right, o1, o2, a1, a2, a3, a4, a5, a7, b5, b1]
        push_cast
        ring
      · have t6 : ¬x = y + 1 := by omega
        have a6 := key m (x - 1) (y + 1) (by omega) (by omega)
        simp only [h1, h2, t1, t2, t3, t4, t5, t6, and_true, if_true, if_false, or_false,
          a1, a2, a3, a4, a5, a6, a7]
        ring

/-! ### The main theorems -/

/-- The number of walks to `(i, 0)` with `m` marked steps ending on the diagonal. -/
theorem K_formula (n i m : ℕ) :
    K n m (i, 0) = ∑ b ∈ range (min i m + 1), cnt Octant n ((i : ℤ) + m - b, (b : ℤ)) := by
  zify
  rw [K_eq n m i 0 le_rfl (by omega), H_formula]
  refine sum_congr rfl fun b hb => (cnt_octant n _ _ (by omega) ?_).symm
  rw [mem_range] at hb
  omega

theorem K_symm (n i m : ℕ) : K n m (i, 0) = K n i (m, 0) := by
  rw [K_formula, K_formula, min_comm]
  simp only [add_comm (i : ℤ) (m : ℤ)]

/-- Hesitating walks with `n` pairs in the octant from the origin to `p`, together with a set of `m`
marked steps ending on the diagonal. -/
def Marked (n m : ℕ) (p : ℤ × ℤ) : Type :=
  {q : List Pair × Finset ℕ // q.1.length = n ∧ Stays Octant q.1 ∧ pos q.1 = p ∧
    q.2 ⊆ contacts q.1 ∧ #q.2 = m}

open Classical in
/-- The marked walks as a finite set. -/
noncomputable def markedEquiv (n m : ℕ) (p : ℤ × ℤ) : Marked n m p ≃
    ((lists n).filter fun w => Stays Octant w ∧ pos w = p).sigma
      fun w => (contacts w).powersetCard m where
  toFun q := ⟨⟨q.1.1, q.1.2⟩, by
    obtain ⟨h1, h2, h3, h4, h5⟩ := q.2
    simp only [mem_sigma, mem_filter, mem_lists, mem_powersetCard]
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩
  invFun q := ⟨(q.1.1, q.1.2), by
    have h := q.2
    simp only [mem_sigma, mem_filter, mem_lists, mem_powersetCard] at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n m : ℕ) (p : ℤ × ℤ) : Finite (Marked n m p) := Finite.of_equiv _ (markedEquiv n m p).symm

theorem card_marked (n m : ℕ) (p : ℤ × ℤ) : Nat.card (Marked n m p) = K n m p := by
  classical
  rw [Nat.card_congr (markedEquiv n m p), Nat.card_eq_finsetCard, card_sigma, K]
  exact sum_congr rfl fun w _ => card_powersetCard _ _

/-- **Conjecture 25** of Burrill, Courtiel, Fusy, Melczer and Mishna. -/
theorem conjecture_25 (n i j : ℕ) : Nat.card (Marked n j (i, 0)) = Nat.card (Marked n i (j, 0)) := by
  rw [card_marked, card_marked, K_symm]

/-- The common value: octant walks without marks that end at `(i + j - b, b)`, `b ≤ min i j`. -/
theorem card_marked_formula (n i j : ℕ) :
    Nat.card (Marked n j (i, 0)) = Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧
      ∃ b : ℕ, b ≤ min i j ∧ pos w = ((i : ℤ) + j - b, (b : ℤ))} := by
  classical
  have e : Nat.card {w : List Pair // w.length = n ∧ Stays Octant w ∧
      ∃ b : ℕ, b ≤ min i j ∧ pos w = ((i : ℤ) + j - b, (b : ℤ))} =
      #((range (min i j + 1)).biUnion fun b =>
        (lists n).filter fun w => Stays Octant w ∧ pos w = ((i : ℤ) + j - b, (b : ℤ))) := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
    simp only [mem_biUnion, mem_range, mem_filter, mem_lists, Nat.lt_succ_iff]
    constructor
    · rintro ⟨h1, h2, b, h3, h4⟩; exact ⟨b, h3, h1, h2, h4⟩
    · rintro ⟨b, h3, h1, h2, h4⟩; exact ⟨h1, h2, b, h3, h4⟩
  rw [card_marked, K_formula, e, card_biUnion]
  · rfl
  · intro a _ b _ hab
    simp only [disjoint_left, mem_filter]
    rintro w ⟨-, -, h1⟩ ⟨-, -, h2⟩
    have := congrArg Prod.snd (h1.symm.trans h2)
    simp only [Nat.cast_inj] at this
    exact hab this

end Hesitating
