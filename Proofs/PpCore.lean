import Mathlib.Data.List.Rotate

/-!
# Palindrome pairs and the morphisms of episturmian words

A palindrome pair is a concatenation of two palindromes, either of which may be empty.  The
morphism `psi a` fixes `a` and sends every other letter `b` to `a b`.  The map `T a u = psi a u ++ [a]`
commutes with reversal.  The central lemma is `Good.T`: if no word `s x x ... x` is a palindrome
pair, then the same holds for `T a s`.
-/

namespace PalPair

open List

variable {α : Type*} [DecidableEq α]

/-- A concatenation of two palindromes, either of which may be empty. -/
def PP (u : List α) : Prop := ∃ p q : List α, p.reverse = p ∧ q.reverse = q ∧ u = p ++ q

omit [DecidableEq α] in
theorem pp_iff_rot (u : List α) : PP u ↔ u.reverse ~r u := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rw [reverse_append, hp, hq]
    exact isRotated_append
  · intro h
    obtain ⟨n, hn, h⟩ := isRotated_iff_mod.1 h.symm
    rw [rotate_eq_drop_append_take hn] at h
    refine ⟨u.take n, u.drop n, ?_, ?_, (take_append_drop n u).symm⟩
    · have h2 : u.drop n ++ u.take n = (u.drop n).reverse ++ (u.take n).reverse := by
        rw [h, ← reverse_append, take_append_drop]
      exact ((append_inj h2 (by simp)).2).symm
    · have h2 : u.drop n ++ u.take n = (u.drop n).reverse ++ (u.take n).reverse := by
        rw [h, ← reverse_append, take_append_drop]
      exact ((append_inj h2 (by simp)).1).symm

omit [DecidableEq α] in
theorem PP.rot {u v : List α} (h : u ~r v) (hu : PP u) : PP v :=
  (pp_iff_rot v).2 ((h.reverse.symm.trans ((pp_iff_rot u).1 hu)).trans h)

/-- The episturmian morphism with separating letter `a`. -/
def psi (a : α) (u : List α) : List α := u.flatMap fun b => if b = a then [a] else [a, b]

/-- The palindromic form of `psi a`. -/
def T (a : α) (u : List α) : List α := psi a u ++ [a]

@[simp] theorem psi_nil (a : α) : psi a [] = [] := rfl

@[simp] theorem psi_cons_self (a : α) (u : List α) : psi a (a :: u) = a :: psi a u := by
  simp [psi]

theorem psi_cons_ne {a b : α} (h : b ≠ a) (u : List α) :
    psi a (b :: u) = a :: b :: psi a u := by
  simp [psi, h]

@[simp] theorem psi_append (a : α) (u v : List α) : psi a (u ++ v) = psi a u ++ psi a v := by
  simp [psi]

theorem psi_replicate (a : α) (n : ℕ) : psi a (replicate n a) = replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ, psi_cons_self, ih]

theorem psi_cons_head (a b : α) (u : List α) : ∃ t, psi a (b :: u) = a :: t := by
  by_cases h : b = a
  · subst h; exact ⟨_, psi_cons_self _ _⟩
  · exact ⟨_, psi_cons_ne h u⟩

theorem psi_head {a c : α} {u r : List α} (h : psi a u = c :: r) : c = a := by
  cases u with
  | nil => simp at h
  | cons b u =>
    obtain ⟨t, ht⟩ := psi_cons_head a b u
    rw [ht] at h
    exact (cons.inj h).1.symm

theorem T_head (a : α) (u : List α) : ∃ t, T a u = a :: t := by
  cases u with
  | nil => exact ⟨[], rfl⟩
  | cons b u =>
    obtain ⟨t, ht⟩ := psi_cons_head a b u
    exact ⟨t ++ [a], by rw [T, ht]; rfl⟩

theorem T_cons_self (a : α) (u : List α) : T a (a :: u) = a :: T a u := by simp [T]

theorem T_cons_ne {a b : α} (h : b ≠ a) (u : List α) : T a (b :: u) = a :: b :: T a u := by
  simp [T, psi_cons_ne h]

theorem psi_rev (a : α) (u : List α) :
    a :: (psi a u).reverse = psi a u.reverse ++ [a] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    by_cases h : b = a
    · subst h
      rw [psi_cons_self, reverse_cons, reverse_cons, psi_append, ← cons_append, ih]
      simp
    · rw [psi_cons_ne h, reverse_cons, reverse_cons, reverse_cons, psi_append, psi_cons_ne h,
        ← cons_append, ← cons_append, ih]
      simp

theorem T_rev (a : α) (u : List α) : (T a u).reverse = T a u.reverse := by
  rw [T, reverse_append, T, ← psi_rev]; rfl

theorem psi_inj {a : α} : ∀ {u v : List α}, psi a u = psi a v → u = v
  | [], [], _ => rfl
  | [], c :: v, h => by
    obtain ⟨t, ht⟩ := psi_cons_head a c v
    rw [ht] at h; simp at h
  | b :: u, [], h => by
    obtain ⟨t, ht⟩ := psi_cons_head a b u
    rw [ht] at h; simp at h
  | b :: u, c :: v, h => by
    by_cases hb : b = a <;> by_cases hc : c = a
    · subst hb; subst hc
      rw [psi_cons_self, psi_cons_self] at h
      rw [psi_inj (cons.inj h).2]
    · subst hb
      rw [psi_cons_self, psi_cons_ne hc] at h
      exact absurd (psi_head (cons.inj h).2) hc
    · subst hc
      rw [psi_cons_self, psi_cons_ne hb] at h
      exact absurd (psi_head (cons.inj h).2.symm) hb
    · rw [psi_cons_ne hb, psi_cons_ne hc] at h
      have h2 := cons.inj (cons.inj h).2
      rw [h2.1, psi_inj h2.2]

theorem T_inj {a : α} {u v : List α} (h : T a u = T a v) : u = v :=
  psi_inj (append_cancel_right h)

/-- An image under `psi a` can be cut in front of any letter `a`. -/
theorem psi_cut {a : α} : ∀ {u x y : List α}, psi a u = x ++ y → (∀ c r, y = c :: r → c = a) →
    ∃ x' y', u = x' ++ y' ∧ x = psi a x' ∧ y = psi a y'
  | u, [], y, h, _ => ⟨[], u, rfl, rfl, h.symm⟩
  | [], e :: x, y, h, _ => by simp at h
  | b :: u, e :: x, y, h, hy => by
    by_cases hb : b = a
    · subst hb
      rw [psi_cons_self, cons_append] at h
      obtain ⟨x', y', h1, h2, h3⟩ := psi_cut (cons.inj h).2 hy
      exact ⟨b :: x', y', by rw [h1]; rfl, by rw [psi_cons_self, ← h2, (cons.inj h).1], h3⟩
    · rw [psi_cons_ne hb, cons_append] at h
      obtain ⟨h0, h1⟩ := cons.inj h
      cases x with
      | nil => exact absurd (hy b _ h1.symm) hb
      | cons f x =>
        rw [cons_append] at h1
        obtain ⟨h4, h5⟩ := cons.inj h1
        obtain ⟨x', y', h1, h2, h3⟩ := psi_cut h5 hy
        exact ⟨b :: x', y', by rw [h1]; rfl, by rw [psi_cons_ne hb, ← h2, h0, h4], h3⟩

theorem rot_of_psi {a : α} {u v : List α} (h : psi a u ~r psi a v) : u ~r v := by
  obtain ⟨n, hn, h⟩ := isRotated_iff_mod.1 h
  rw [rotate_eq_drop_append_take hn] at h
  obtain ⟨x', y', h1, h2, h3⟩ := psi_cut (take_append_drop n (psi a u)).symm (by
    intro c r hr
    rw [hr, cons_append] at h
    exact psi_head h.symm)
  rw [h2, h3, ← psi_append] at h
  rw [h1, ← psi_inj h]
  exact isRotated_append

theorem PP.of_psi {a : α} {u : List α} (h : PP (psi a u)) : PP u := by
  rw [pp_iff_rot] at h ⊢
  refine rot_of_psi (a := a) (IsRotated.trans ?_ h)
  have h1 := psi_rev a u
  cases h2 : u.reverse with
  | nil => rw [reverse_eq_nil_iff.1 h2]; exact IsRotated.refl _
  | cons b t =>
    obtain ⟨s, hs⟩ := psi_cons_head a b t
    rw [h2, hs, cons_append] at h1
    rw [(cons.inj h1).2, hs]
    exact (isRotated_append (l := [a]) (l' := s))

/-- Two adjacent letters of `T a u` are never both different from `a`. -/
theorem noadj {a b c : α} (hb : b ≠ a) (hc : c ≠ a) (u : List α) : ¬ [b, c] <:+: T a u := by
  induction u with
  | nil =>
    intro h
    have := h.length_le
    simp [T] at this
  | cons e u ih =>
    obtain ⟨t, ht⟩ := T_head a u
    by_cases he : e = a
    · subst he
      rw [T_cons_self, infix_cons_iff, cons_prefix_cons]
      rintro (h | h)
      · exact hb h.1
      · exact ih h
    · rw [T_cons_ne he, infix_cons_iff, infix_cons_iff, cons_prefix_cons, cons_prefix_cons, ht,
        cons_prefix_cons, ← ht]
      rintro (h | h | h)
      · exact hb h.1
      · have h3 := h.2
        rw [ht, cons_prefix_cons] at h3
        exact hc h3.1
      · exact ih h

omit [DecidableEq α] in
/-- A block of at least two letters `z` that is longer than all others must be fixed. -/
theorem pal_of_block {t : List α} {z : α} {M : ℕ} (hM : 2 ≤ M) (h0 : t ≠ [])
    (hh : ∀ s, t ≠ z :: s) (hl : ∀ s, t ≠ s ++ [z]) (hz : ¬ [z, z] <:+: t)
    (h : PP (t ++ replicate M z)) : t.reverse = t := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  rcases append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · have h3 := (append_eq_replicate_iff.1 h2.symm).2.1
    cases hn : a'.length with
    | zero =>
      rw [length_eq_zero_iff.1 hn, append_nil] at h1
      rw [← h1]; exact hp
    | succ j =>
      exfalso
      rw [hn, replicate_succ] at h3
      cases t with
      | nil => exact h0 rfl
      | cons e s =>
        have h4 : a' = replicate j z ++ [z] := by rw [h3, ← replicate_succ, replicate_succ']
        rw [h1, reverse_append, h4, reverse_append, reverse_singleton] at hp
        exact hh s (by rw [← (cons.inj hp).1])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
    have h5 : z :: z :: (replicate m z ++ c'.reverse) = c' ++ replicate (m + 2) z := by
      rw [← h2, ← hq, h2, reverse_append, reverse_replicate]; rfl
    rcases c' with - | ⟨e, - | ⟨f, g⟩⟩
    · rw [append_nil] at h1; rw [h1]; exact hp
    · exfalso
      rw [cons_append] at h5
      exact hl p (by rw [h1, ← (cons.inj h5).1])
    · exfalso
      rw [cons_append, cons_append] at h5
      obtain ⟨h6, h7⟩ := cons.inj h5
      refine hz ⟨p, g, ?_⟩
      rw [h1, ← h6, ← (cons.inj h7).1]; simp

/-- `s` is not a palindrome, and no word `s x ... x` with at least one `x` is a palindrome pair. -/
def Good (x : α) (s : List α) : Prop :=
  s.reverse ≠ s ∧ ∀ m, ¬ PP (s ++ replicate (m + 1) x)

theorem Good.T {x : α} {s : List α} (h : Good x s) (a : α) : Good x (T a s) := by
  have hn : (PalPair.T a s).reverse ≠ PalPair.T a s := by
    rw [T_rev]; exact fun h2 => h.1 (T_inj h2)
  refine ⟨hn, fun m hm => ?_⟩
  by_cases ha : a = x
  · subst ha
    refine h.2 (m + 1) (PP.of_psi (a := a) ?_)
    rw [psi_append, psi_replicate, replicate_succ (n := m + 1)]
    simpa [PalPair.T] using hm
  · cases m with
    | zero =>
      refine h.2 0 (PP.of_psi (a := a) ?_)
      rw [psi_append]
      simpa [PalPair.T, psi_cons_ne (Ne.symm ha)] using hm
    | succ m =>
      obtain ⟨t, ht⟩ := T_head a s
      refine hn (pal_of_block (M := m + 1 + 1) (by omega) (by rw [ht]; simp) ?_ ?_
        (noadj (Ne.symm ha) (Ne.symm ha) s) hm)
      · intro r hr
        rw [ht] at hr
        exact ha (cons.inj hr).1
      · intro r hr
        have h2 : [a] = [x] := (append_inj' (hr : psi a s ++ [a] = r ++ [x]) rfl).2
        exact ha (cons.inj h2).1

/-- First source of good words: a word cut inside a block. -/
theorem good_of_cut {a b x : α} {w u : List α} (hw : w <:+: T a u) (ha : ∃ t, w = a :: t)
    (hb : ∃ t, w = t ++ [b]) (hab : b ≠ a) (hxa : x ≠ a) (hxb : x ≠ b) : Good x w := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨s', hs'⟩ := hb
  have hn : w.reverse ≠ w := by
    intro h
    rw [hs, ← hs, hs', reverse_append] at h
    rw [← hs', hs] at h
    exact hab (cons.inj h).1
  refine ⟨hn, fun m hm => ?_⟩
  cases m with
  | succ m =>
    refine hn (pal_of_block (M := m + 1 + 1) (by omega) (by rw [hs]; simp) ?_ ?_
      (fun h => noadj hxa hxa u (h.trans hw)) hm)
    · intro r hr
      rw [hs] at hr
      exact hxa (cons.inj hr).1.symm
    · intro r hr
      rw [hs'] at hr
      exact hxb (cons.inj (append_inj' hr rfl).2).1.symm
  | zero =>
    obtain ⟨p, q, hp, hq, h⟩ := hm
    have h : w ++ [x] = p ++ q := h
    rcases eq_nil_or_concat q with rfl | ⟨q', e, rfl⟩
    · rw [append_nil] at h
      rw [← h, reverse_append, hs] at hp
      exact hxa (cons.inj hp).1
    · rw [concat_eq_append, ← append_assoc] at h
      obtain ⟨h1, h2⟩ := append_inj' h rfl
      obtain rfl := (cons.inj h2).1
      rcases eq_nil_or_concat q' with rfl | ⟨q'', e, rfl⟩
      · rw [append_nil] at h1
        exact hn (by rw [h1]; exact hp)
      · rw [concat_eq_append] at h1 hq
        have h3 : e = b := by
          rw [hs', ← append_assoc] at h1
          exact (cons.inj (append_inj' h1 rfl).2).1.symm
        subst h3
        rw [concat_eq_append, reverse_append, reverse_append] at hq
        have hq : x :: e :: q''.reverse = q'' ++ [e] ++ [x] := hq
        rcases q'' with - | ⟨f, - | ⟨g, r⟩⟩
        · exact hxb (cons.inj hq).1
        · obtain rfl : x = f := (cons.inj hq).1
          exact noadj hxa hab u (IsInfix.trans ⟨p, [], by rw [h1]; simp⟩ hw)
        · obtain ⟨h4, h5⟩ := cons.inj hq
          obtain rfl : x = f := h4
          obtain rfl : e = g := (cons.inj h5).1
          exact noadj hxa hab u (IsInfix.trans ⟨p, r ++ [e], by rw [h1]; simp⟩ hw)

/-- Second source of good words: the shifted central word. -/
theorem good_shift {y z r0 : α} {r : List α} (hz : z ≠ y) (h0 : r0 ≠ y) :
    Good z (z :: (T y (r0 :: r) ++ [y])) := by
  constructor
  · intro h
    rw [reverse_cons, reverse_append, reverse_singleton] at h
    exact hz (cons.inj h).1.symm
  · intro m hm
    have e : T y (r0 :: r) ++ [y] = T y (r0 :: r ++ [y]) := by
      rw [T, T, psi_append (u := r0 :: r), psi_cons_self, psi_nil]
    rw [e] at hm
    have h1 : PP (T y (r0 :: r ++ [y]) ++ replicate (m + 2) z) := by
      refine PP.rot ?_ hm
      rw [replicate_succ' (n := m + 1), ← append_assoc]
      exact isRotated_append (l := [z])
    obtain ⟨t, ht⟩ := T_head y (r0 :: r ++ [y])
    have h2 := pal_of_block (by omega) (by rw [ht]; simp) (by
      intro s hs
      rw [ht] at hs
      exact hz (cons.inj hs).1.symm) (by
      intro s hs
      exact hz (cons.inj (append_inj' (hs : psi y _ ++ [y] = s ++ [z]) rfl).2).1.symm)
      (noadj hz hz _) h1
    rw [T_rev] at h2
    have h3 := T_inj h2
    rw [reverse_append] at h3
    exact h0 (cons.inj h3).1.symm

end PalPair
