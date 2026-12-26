import Proofs.KmDefs
import Mathlib.Data.Set.Card

/-! The stack machine for the consecutive pattern 213, written as a direct recursion on words, and
the two-term recursion for the number of its preimages. -/

namespace Km

/-- Output of the machine from a given stack (top first). Each input pops at most one entry. -/
def run : List ℕ → List ℕ → List ℕ
  | s, [] => s
  | [], x :: xs => run [x] xs
  | [a], x :: xs => run [x, a] xs
  | a :: b :: s, x :: xs =>
    if a < x ∧ x < b then a :: run (x :: b :: s) xs else run (x :: a :: b :: s) xs
termination_by _ l => l.length

/-- The sorting map. -/
def sc (l : List ℕ) : List ℕ := run [] l

theorem run_append (c : ℕ) : ∀ (xs : List ℕ) (a b : ℕ) (s : List ℕ),
    run (a :: b :: (s ++ [c])) xs = run (a :: b :: s) xs ++ [c]
  | [], a, b, s => by simp [run]
  | x :: xs, a, b, s => by
    rw [run, run]
    split_ifs
    · rw [run_append c xs]; rfl
    · exact run_append c xs x a (b :: s)

theorem sc_nil : sc [] = [] := by simp [sc, run]
theorem sc_one (r : ℕ) : sc [r] = [r] := by simp [sc, run]
theorem sc_two (r x : ℕ) : sc [r, x] = [x, r] := by simp [sc, run]
theorem sc_cons (r x y : ℕ) (ys : List ℕ) :
    sc (r :: x :: y :: ys) =
      if x < y ∧ y < r then x :: sc (r :: y :: ys) else sc (x :: y :: ys) ++ [r] := by
  simp only [sc, run]
  split_ifs
  · rfl
  · exact run_append r ys y x []

theorem length_sc : ∀ l : List ℕ, (sc l).length = l.length
  | [] => by simp [sc_nil]
  | [r] => by simp [sc_one]
  | [r, x] => by simp [sc_two]
  | r :: x :: y :: ys => by
    rw [sc_cons]
    split_ifs
    · simp [length_sc (r :: y :: ys)]
    · simp [length_sc (x :: y :: ys)]
termination_by l => l.length

/-- The first input letter comes out last. -/
theorem sc_last : ∀ (r : ℕ) (l : List ℕ), ∃ m, sc (r :: l) = m ++ [r]
  | r, [] => ⟨[], by simp [sc_one]⟩
  | r, [x] => ⟨[x], by simp [sc_two]⟩
  | r, x :: y :: ys => by
    rw [sc_cons]
    split_ifs
    · obtain ⟨m, hm⟩ := sc_last r (y :: ys)
      exact ⟨x :: m, by simp [hm]⟩
    · exact ⟨_, rfl⟩
termination_by _ l => l.length

/-- The second input letter comes out first or last but one. -/
theorem sc_second (r x : ℕ) (l : List ℕ) :
    (∃ m, sc (r :: x :: l) = x :: m) ∨ ∃ m, sc (r :: x :: l) = m ++ [x, r] := by
  cases l with
  | nil => exact Or.inl ⟨[r], sc_two r x⟩
  | cons y ys =>
    rw [sc_cons]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · obtain ⟨m, hm⟩ := sc_last x (y :: ys)
      exact Or.inr ⟨m, by simp [hm]⟩

/-- Preimages whose second letter is the first letter of `p` (and not the last but one). -/
def A (p : List ℕ) : Set (List ℕ) :=
  {t | sc t = p ∧ t.getD 1 0 = p.getD 0 0 ∧ p.getD 0 0 ≠ p.getD (p.length - 2) 0}

/-- Preimages whose second letter is the last but one letter of `p`. -/
def B (p : List ℕ) : Set (List ℕ) := {t | sc t = p ∧ t.getD 1 0 = p.getD (p.length - 2) 0}

/-- Insert `x` as second letter. -/
def ins (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: t => r :: x :: t

theorem ins_injective (x : ℕ) : Function.Injective (ins x) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ins]

theorem getD_pen (m : List ℕ) (x r : ℕ) :
    (m ++ [x, r]).getD ((m ++ [x, r]).length - 2) 0 = x := by
  simp

theorem A_eq (p0 : ℕ) (m : List ℕ) (s r : ℕ) (hs : p0 ≠ s) :
    A (p0 :: (m ++ [s, r])) =
      ins p0 '' ({t | t ∈ A (m ++ [s, r]) ∧
          p0 < (m ++ [s, r]).getD 0 0 ∧ (m ++ [s, r]).getD 0 0 < r} ∪
        {t | t ∈ B (m ++ [s, r]) ∧ p0 < s ∧ s < r}) := by
  have e1 : (p0 :: (m ++ [s, r])).getD ((p0 :: (m ++ [s, r])).length - 2) 0 = s :=
    getD_pen (p0 :: m) s r
  ext t
  constructor
  · rintro ⟨h, h1, -⟩
    have hl := length_sc t
    rw [h] at hl
    match t, hl with
    | [], hl => simp at hl
    | [x], hl => simp at hl
    | [x, y], hl => simp at hl
    | r' :: x :: y :: ys, hl =>
      have hx : x = p0 := by simpa using h1
      subst hx
      rw [sc_cons] at h
      split_ifs at h with hc
      · have h' : sc (r' :: y :: ys) = m ++ [s, r] := by simpa using h
        have hr : r' = r := by
          obtain ⟨m', hm'⟩ := sc_last r' (y :: ys)
          rw [h'] at hm'
          have := congrArg List.getLast? hm'
          simpa using this.symm
        subst hr
        refine ⟨r' :: y :: ys, ?_, rfl⟩
        by_cases hy : y = s
        · subst hy
          exact Or.inr ⟨⟨h', by rw [getD_pen]; rfl⟩, hc⟩
        · have h0 : y = (m ++ [s, r']).getD 0 0 := by
            rcases sc_second r' y ys with ⟨m', hm'⟩ | ⟨m', hm'⟩
            · rw [h'] at hm'; rw [hm']; rfl
            · rw [h'] at hm'
              have h2 := getD_pen m s r'
              rw [hm', getD_pen] at h2
              exact absurd h2 hy
          refine Or.inl ⟨⟨h', h0, ?_⟩, ?_⟩
          · rw [getD_pen, ← h0]; exact hy
          · rw [← h0]; exact hc
      · exfalso
        obtain ⟨m', hm'⟩ := sc_last x (y :: ys)
        rw [hm'] at h
        have h2 := getD_pen m' x r'
        rw [show m' ++ [x, r'] = x :: (m ++ [s, r]) by rw [← h]; simp, e1] at h2
        exact hs h2.symm
  · rintro ⟨t, ht, rfl⟩
    have key : ∀ t, sc t = m ++ [s, r] → p0 < t.getD 1 0 → t.getD 1 0 < r →
        ins p0 t ∈ A (p0 :: (m ++ [s, r])) := by
      intro t h h1 h2
      have hl := length_sc t
      rw [h] at hl
      match t, hl with
      | [], hl => simp at hl
      | [x], hl => simp at hl
      | r' :: y :: ys, hl =>
        have hr : r' = r := by
          obtain ⟨m', hm'⟩ := sc_last r' (y :: ys)
          rw [h] at hm'
          have := congrArg List.getLast? hm'
          simpa using this.symm
        subst hr
        refine ⟨?_, rfl, ?_⟩
        · change sc (r' :: p0 :: y :: ys) = _
          rw [sc_cons, ite_eq_left ⟨by simpa using h1, by simpa using h2⟩, h]
        · rw [e1]; exact hs
    rcases ht with ⟨⟨h, h1, -⟩, h2, h3⟩ | ⟨⟨h, h1⟩, h2, h3⟩
    · exact key t h (by rw [h1]; exact h2) (by rw [h1]; exact h3)
    · rw [getD_pen] at h1
      exact key t h (by rw [h1]; exact h2) (by rw [h1]; exact h3)

theorem B_eq (m : List ℕ) (q s r : ℕ) (hs : (m ++ [q, s]).getD 0 0 ≠ s) :
    B (m ++ [q, s] ++ [r]) =
      (r :: ·) '' ({t | t ∈ A (m ++ [q, s]) ∧
          ¬(s < (m ++ [q, s]).getD 0 0 ∧ (m ++ [q, s]).getD 0 0 < r)} ∪
        {t | t ∈ B (m ++ [q, s]) ∧ ¬(s < q ∧ q < r)}) := by
  have e1 : (m ++ [q, s] ++ [r]).getD ((m ++ [q, s] ++ [r]).length - 2) 0 = s := by
    have := getD_pen (m ++ [q]) s r
    simp
  have e0 : (m ++ [q, s] ++ [r]).getD 0 0 = (m ++ [q, s]).getD 0 0 := by
    cases m <;> simp
  ext t
  constructor
  · rintro ⟨h, h1⟩
    rw [e1] at h1
    have hl := length_sc t
    rw [h] at hl
    match t, hl with
    | [], hl => simp at hl
    | [x], hl => simp at hl
    | [x, y], hl => simp at hl
    | r' :: x :: y :: ys, hl =>
      have hx : x = s := by simpa using h1
      subst hx
      rw [sc_cons] at h
      split_ifs at h with hc
      · exfalso
        apply hs
        rw [← e0, ← h]
        rfl
      · obtain ⟨h', hr⟩ := List.append_inj' h rfl
        have hr : r' = r := by simpa using hr
        subst hr
        refine ⟨x :: y :: ys, ?_, rfl⟩
        by_cases hy : y = q
        · subst hy
          exact Or.inr ⟨⟨h', by rw [getD_pen]; rfl⟩, hc⟩
        · have h0 : y = (m ++ [q, x]).getD 0 0 := by
            rcases sc_second x y ys with ⟨m', hm'⟩ | ⟨m', hm'⟩
            · rw [h'] at hm'; rw [hm']; rfl
            · rw [h'] at hm'
              have h2 := getD_pen m q x
              rw [hm', getD_pen] at h2
              exact absurd h2 hy
          refine Or.inl ⟨⟨h', h0, ?_⟩, ?_⟩
          · rw [getD_pen, ← h0]; exact hy
          · rw [← h0]; exact hc
  · rintro ⟨t, ht, rfl⟩
    have key : ∀ t, sc t = m ++ [q, s] → ¬(s < t.getD 1 0 ∧ t.getD 1 0 < r) →
        r :: t ∈ B (m ++ [q, s] ++ [r]) := by
      intro t h h1
      have hl := length_sc t
      rw [h] at hl
      match t, hl with
      | [], hl => simp at hl
      | [x], hl => simp at hl
      | s' :: y :: ys, hl =>
        have hr : s' = s := by
          obtain ⟨m', hm'⟩ := sc_last s' (y :: ys)
          rw [h] at hm'
          have := congrArg List.getLast? hm'
          simpa using this.symm
        subst hr
        refine ⟨?_, by rw [e1]; rfl⟩
        rw [sc_cons, ite_eq_right (by simpa using h1), h]
    rcases ht with ⟨⟨h, h1, -⟩, h2⟩ | ⟨⟨h, h1⟩, h2⟩
    · exact key t h (by rw [h1]; exact h2)
    · rw [getD_pen] at h1
      exact key t h (by rw [h1]; exact h2)

theorem disjoint_A_B (p : List ℕ) : Disjoint (A p) (B p) := by
  rw [Set.disjoint_left]
  rintro t ⟨-, h1, h2⟩ ⟨-, h3⟩
  exact h2 (h1.symm.trans h3)

theorem encard_sep (S : Set (List ℕ)) (c : Prop) [Decidable c] (n : ℕ) (h : S.encard = n) :
    {t | t ∈ S ∧ c}.encard = ((if c then n else 0 : ℕ) : ℕ∞) := by
  by_cases hc : c <;> simp [hc, h]

theorem encard_union_sep (p : List ℕ) (c d : Prop) [Decidable c] [Decidable d] (x : ℕ × ℕ)
    (h : (A p).encard = x.1 ∧ (B p).encard = x.2) :
    ({t | t ∈ A p ∧ c} ∪ {t | t ∈ B p ∧ d}).encard =
      (((if c then x.1 else 0) + (if d then x.2 else 0) : ℕ) : ℕ∞) := by
  rw [Set.encard_union_eq, encard_sep _ _ _ h.1, encard_sep _ _ _ h.2, Nat.cast_add]
  exact (disjoint_A_B p).mono (fun _ h => h.1) (fun _ h => h.1)

theorem exists_ends (l : List ℕ) (h : 2 ≤ l.length) : ∃ m s r, l = m ++ [s, r] := by
  rcases List.eq_nil_or_concat' l with rfl | ⟨l', r, rfl⟩
  · simp at h
  · rcases List.eq_nil_or_concat' l' with rfl | ⟨m, s, rfl⟩
    · simp at h
    · exact ⟨m, s, r, by simp⟩

theorem encard_AB : ∀ (k : ℕ) (p : List ℕ),
    2 ≤ p.length → p.length ≤ k + 2 → p.Nodup →
    (A p).encard = (abAux k p).1 ∧ (B p).encard = (abAux k p).2 := by
  have base : ∀ p : List ℕ, p.length = 2 → (A p).encard = 0 ∧ (B p).encard = 1 := by
    intro p hp
    match p, hp with
    | [s, r], _ =>
      constructor
      · rw [Set.encard_eq_zero]
        ext t
        simp [A]
      · rw [Set.encard_eq_one]
        refine ⟨[r, s], ?_⟩
        ext t
        constructor
        · rintro ⟨h, -⟩
          have hl := length_sc t
          rw [h] at hl
          match t, hl with
          | [x, y], _ =>
            rw [sc_two] at h
            simp only [Set.mem_singleton_iff, List.cons.injEq, and_true] at h ⊢
            exact ⟨h.2, h.1⟩
        · rintro rfl
          exact ⟨sc_two r s, by simp⟩
  intro k
  induction k with
  | zero =>
    intro p h2 h3 _
    simpa [abAux] using base p (by omega)
  | succ k ih =>
    intro p h2 h3 hn
    by_cases hp : p.length ≤ 2
    · simpa [abAux, hp] using base p (by omega)
    · match p, hp with
      | p0 :: p', hp =>
        obtain ⟨m, s, r, rfl⟩ := exists_ends p' (by simp at hp; omega)
        have hs : p0 ≠ s := by rintro rfl; simp at hn
        obtain ⟨m', q, z, hz⟩ := exists_ends (p0 :: (m ++ [s])) (by simp)
        have hzs : z = s := by
          have h : (p0 :: m) ++ [s] = (m' ++ [q]) ++ [z] := by simpa using hz
          simpa using (List.append_inj' h rfl).2.symm
        subst hzs
        have hp' : p0 :: (m ++ [z, r]) = m' ++ [q, z] ++ [r] := by rw [← hz]; simp
        have ht := ih (m ++ [z, r]) (by simp) (by simpa using h3) (List.nodup_cons.mp hn).2
        have hi := ih (m' ++ [q, z]) (by simp)
          (by have := congrArg List.length hp'; simp at this h3 ⊢; omega)
          (by rw [hp'] at hn; exact (List.nodup_append.mp hn).1)
        have g0 : (m' ++ [q, z]).getD 0 0 = p0 := by rw [← hz]; rfl
        have gq : (p0 :: (m ++ [z, r])).getD ((p0 :: (m ++ [z, r])).length - 3) 0 = q := by
          rw [hp']; simp
        have gs : (p0 :: (m ++ [z, r])).getD ((p0 :: (m ++ [z, r])).length - 2) 0 = z :=
          getD_pen (p0 :: m) z r
        have gr : (p0 :: (m ++ [z, r])).getD ((p0 :: (m ++ [z, r])).length - 1) 0 = r := by
          rw [hp']; simp
        have gd : (p0 :: (m ++ [z, r])).dropLast = m' ++ [q, z] := by rw [hp']; simp
        have g1 : (p0 :: (m ++ [z, r])).getD 1 0 = (m ++ [z, r]).getD 0 0 := rfl
        have g00 : (p0 :: (m ++ [z, r])).getD 0 0 = p0 := rfl
        rw [abAux, ite_eq_right hp]
        dsimp only
        rw [gq, gs, gr, gd, g1, g00, List.tail_cons]
        constructor
        · rw [A_eq p0 m z r hs, (ins_injective p0).encard_image,
            encard_union_sep _ _ _ _ ht]
        · conv_lhs => rw [hp']
          rw [B_eq m' q z r (by rw [g0]; exact hs), (List.cons_injective).encard_image,
            encard_union_sep _ _ _ _ hi, g0]
          simp only [ite_not]

theorem abAux_fuel : ∀ (k : ℕ) (l : List ℕ),
    l.length ≤ k + 2 → abAux k l = abAux (k + 1) l := by
  intro k
  induction k with
  | zero => intro l h; simp only [abAux]; rw [ite_eq_left (by omega)]
  | succ k ih =>
    intro l h
    rw [abAux, abAux]
    by_cases h2 : l.length ≤ 2
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2,
        ih l.tail (by simp; omega), ih l.dropLast (by simp; omega)]

/-- The number of preimages of a word with distinct letters is `fert`. -/
theorem encard_preimage (p : List ℕ) (h2 : 2 ≤ p.length) (hn : p.Nodup) :
    {t | sc t = p}.encard = fert p := by
  have h := encard_AB p.length p h2 (by omega) hn
  have e : {t | sc t = p} = A p ∪ B p := by
    ext t
    constructor
    · intro h
      have hl := length_sc t
      rw [show sc t = p from h] at hl
      by_cases hb : t.getD 1 0 = p.getD (p.length - 2) 0
      · exact Or.inr ⟨h, hb⟩
      · refine Or.inl ⟨h, ?_⟩
        have : t.getD 1 0 = p.getD 0 0 := by
          match t, hl with
          | [], hl => have : p.length = 0 := hl; omega
          | [x], hl => have : p.length = 1 := hl; omega
          | r :: x :: l, _ =>
            rcases sc_second r x l with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [show sc _ = p from h] at hm; rw [hm]; rfl
            · exfalso; apply hb
              rw [show sc _ = p from h] at hm; rw [hm, getD_pen]; rfl
        exact ⟨this, this ▸ hb⟩
    · rintro (h | h) <;> exact h.1
  rw [e, Set.encard_union_eq (disjoint_A_B p), h.1, h.2, fert, ab, Nat.cast_add]

end Km
