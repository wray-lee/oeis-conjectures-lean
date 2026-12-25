import Proofs.ShComb

/-!
# Normal forms of runs of a pop shuffle queue

A block is a list of numbers of shuffles, the first entry belonging to the largest size.
Entry number `j` from the end counts the shuffles made while the device holds `2 j` or `2 j + 1`
cards.  A run is a list of blocks, the last block first.
-/

namespace ShQ

/-- Position after the shuffles of a block, `f j` being the effect of one shuffle on `2 j` cards. -/
def pos (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], i => i
  | e :: t, i => if i ≤ 2 * (t.length + 1) then (f (t.length + 1))^[e] (pos f t i) else i

/-- Number of cards of a block. -/
def size : List ℕ → ℕ
  | [] => 1
  | e :: t => 2 * (t.length + 1) + (e - 1)

/-- Blocks in normal form. -/
def Good (t : List ℕ) : Prop := (∀ e ∈ t, e ≤ 2) ∧ t.head? ≠ some 0 ∧ t.getLast? ≠ some 2

/-- Number of cards of a run. -/
def tot : List (List ℕ) → ℕ
  | [] => 0
  | t :: r => tot r + size t

/-- Position after a run. -/
def op (f : ℕ → ℕ → ℕ) : List (List ℕ) → ℕ → ℕ
  | [], i => i
  | t :: r, i => if i ≤ tot r then op f r i else tot r + pos f t (i - tot r)

/-- The properties of a shuffle that are used. -/
structure Meth (f : ℕ → ℕ → ℕ) : Prop where
  maps : ∀ j i, 1 ≤ i → i ≤ 2 * j → 1 ≤ f j i ∧ f j i ≤ 2 * j
  inj : ∀ j i i', 1 ≤ i → i ≤ 2 * j → 1 ≤ i' → i' ≤ 2 * j → f j i = f j i' → i = i'
  one : ∀ i, 1 ≤ i → i ≤ 2 → f 1 (f 1 i) = i
  sep : ∀ j, 2 ≤ j → ∀ e e', e ≤ 2 → e' ≤ 2 → (f j)^[e] (2 * j) = (f j)^[e'] (2 * j) → e = e'
  sep1 : f 1 2 ≠ 2

/-- The number of cards of the last block is determined by the run. -/
def LastEq (f : ℕ → ℕ → ℕ) : Prop := ∀ t r t' r', Good t → Good t' → (∀ u ∈ r, Good u) →
  (∀ u ∈ r', Good u) → tot (t :: r) = tot (t' :: r') →
  (∀ i, 1 ≤ i → i ≤ tot (t :: r) → op f (t :: r) i = op f (t' :: r') i) → size t = size t'

section
variable {f : ℕ → ℕ → ℕ}

lemma pos_big (t : List ℕ) {i : ℕ} (h : 2 * t.length < i) : pos f t i = i := by
  cases t with
  | nil => rfl
  | cons e t => simp only [pos, List.length_cons] at *; rw [ite_eq_right (by omega)]

lemma Meth.iter (hf : Meth f) {j i : ℕ} (e : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * j) :
    1 ≤ (f j)^[e] i ∧ (f j)^[e] i ≤ 2 * j := by
  induction e with
  | zero => exact ⟨h1, h2⟩
  | succ e ih => rw [Function.iterate_succ_apply']; exact hf.maps _ _ ih.1 ih.2

lemma Meth.iter_inj (hf : Meth f) {j i i' : ℕ} (e : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * j) (h1' : 1 ≤ i')
    (h2' : i' ≤ 2 * j) (h : (f j)^[e] i = (f j)^[e] i') : i = i' := by
  induction e with
  | zero => exact h
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have a := hf.iter e h1 h2
    have b := hf.iter e h1' h2'
    exact ih (hf.inj _ _ _ a.1 a.2 b.1 b.2 h)

lemma Meth.pos_mem (hf : Meth f) (t : List ℕ) {m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    (hm : 2 * t.length ≤ m) : 1 ≤ pos f t i ∧ pos f t i ≤ m := by
  induction t generalizing m with
  | nil => exact ⟨h1, h2⟩
  | cons e t ih =>
    simp only [pos, List.length_cons] at *
    split_ifs with h
    · have := ih (m := 2 * (t.length + 1)) h (by omega)
      have := hf.iter e this.1 this.2
      omega
    · exact ⟨h1, h2⟩

lemma Meth.pos_inj (hf : Meth f) (t : List ℕ) {i i' : ℕ} (h1 : 1 ≤ i) (h1' : 1 ≤ i')
    (h : pos f t i = pos f t i') : i = i' := by
  induction t with
  | nil => exact h
  | cons e t ih =>
    simp only [pos] at h
    have a : ∀ i, 1 ≤ i → i ≤ 2 * (t.length + 1) → 1 ≤ pos f t i ∧ pos f t i ≤ 2 * (t.length + 1) :=
      fun i h h' => hf.pos_mem t h h' (by omega)
    split_ifs at h with h2 h3 h3
    · exact ih (hf.iter_inj e (a i h1 h2).1 (a i h1 h2).2 (a i' h1' h3).1 (a i' h1' h3).2 h)
    · have := hf.iter e (a i h1 h2).1 (a i h1 h2).2
      omega
    · have := hf.iter e (a i' h1' h3).1 (a i' h1' h3).2
      omega
    · exact h

lemma good_tail {e : ℕ} {t : List ℕ} (h1 : ∀ x ∈ e :: t, x ≤ 2) (h2 : (e :: t).getLast? ≠ some 2) :
    (∀ x ∈ t, x ≤ 2) ∧ t.getLast? ≠ some 2 := by
  refine ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), ?_⟩
  cases t with
  | nil => simp
  | cons a t => simpa [List.getLast?_cons_cons] using h2

/-- A block is determined by its effect and its length. -/
lemma Meth.block_inj (hf : Meth f) : ∀ t t' : List ℕ, t.length = t'.length → (∀ x ∈ t, x ≤ 2) →
    (∀ x ∈ t', x ≤ 2) → t.getLast? ≠ some 2 → t'.getLast? ≠ some 2 →
    (∀ i, 1 ≤ i → i ≤ 2 * t.length → pos f t i = pos f t' i) → t = t' := by
  intro t
  induction t with
  | nil => intro t' h _ _ _ _ _; exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons e t ih =>
    rintro (_ | ⟨e', t'⟩) hl h1 h1' h2 h2' h
    · simp at hl
    have hl' : t.length = t'.length := by simpa using hl
    have he := h1 e (by simp)
    have he' := h1' e' (by simp)
    have hee : e = e' := by
      have := h (2 * (t.length + 1)) (by omega) (by simp)
      simp only [pos, ← hl', le_refl, if_true] at this
      rw [pos_big t (by omega), pos_big t' (by omega)] at this
      by_cases h3 : t.length = 0
      · have ht : t = [] := List.length_eq_zero_iff.1 h3
        have ht' : t' = [] := List.length_eq_zero_iff.1 (by omega)
        subst ht ht'
        have a1 : e ≠ 2 := by simpa using h2
        have a2 : e' ≠ 2 := by simpa using h2'
        have b1 : e = 0 ∨ e = 1 := by omega
        have b2 : e' = 0 ∨ e' = 1 := by omega
        have := hf.sep1
        rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;>
          simp only [List.length_nil, Nat.zero_add, Function.iterate_zero, id, Function.iterate_one,
            Nat.mul_one] at this <;> omega
      · exact hf.sep _ (by omega) e e' he he' this
    subst hee
    obtain ⟨a1, a2⟩ := good_tail h1 h2
    obtain ⟨b1, b2⟩ := good_tail h1' h2'
    rw [ih t' hl' a1 b1 a2 b2 ?_]
    intro i hi1 hi2
    have := h i hi1 (by simp; omega)
    simp only [pos, ← hl'] at this
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at this
    have c1 := hf.pos_mem t (m := 2 * (t.length + 1)) hi1 (by omega) (by omega)
    have c2 := hf.pos_mem t' (m := 2 * (t.length + 1)) hi1 (by omega) (by omega)
    exact hf.iter_inj e c1.1 c1.2 c2.1 c2.2 this

lemma size_pos (t : List ℕ) : 1 ≤ size t := by
  cases t <;> simp only [size] <;> omega

lemma two_len_le (t : List ℕ) : 2 * t.length ≤ size t := by
  cases t <;> simp only [size, List.length_cons, List.length_nil] <;> omega

lemma Good.len {t t' : List ℕ} (h : Good t) (h' : Good t') (hs : size t = size t') :
    t.length = t'.length := by
  have a : ∀ {t}, Good t → ∀ e s, t = e :: s → e = 1 ∨ e = 2 := by
    rintro t ⟨h1, h2, -⟩ e s rfl
    have := h1 e (by simp)
    have : e ≠ 0 := by simpa using h2
    omega
  cases t with
  | nil =>
    cases t' with
    | nil => rfl
    | cons e' t' => simp only [size] at hs; omega
  | cons e t =>
    cases t' with
    | nil => simp only [size] at hs; omega
    | cons e' t' =>
      have := a h e t rfl
      have := a h' e' t' rfl
      simp only [size, List.length_cons] at *
      omega

lemma Meth.op_mem (hf : Meth f) (r : List (List ℕ)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ tot r) :
    1 ≤ op f r i ∧ op f r i ≤ tot r := by
  induction r with
  | nil => exact ⟨h1, h2⟩
  | cons t r ih =>
    simp only [op, tot] at *
    split_ifs with h
    · have := ih h
      omega
    · have := hf.pos_mem t (i := i - tot r) (m := size t) (by omega) (by omega) (two_len_le t)
      omega

lemma Meth.op_inj (hf : Meth f) (r : List (List ℕ)) {i i' : ℕ} (h1 : 1 ≤ i) (h1' : 1 ≤ i')
    (h2 : i ≤ tot r) (h2' : i' ≤ tot r) (h : op f r i = op f r i') : i = i' := by
  induction r with
  | nil => exact h
  | cons t r ih =>
    simp only [op, tot] at *
    split_ifs at h with h3 h4 h4
    · exact ih h3 h4 h
    · have := hf.op_mem r h1 h3
      have := hf.pos_mem t (i := i' - tot r) (m := size t) (by omega) (by omega) (two_len_le t)
      omega
    · have := hf.op_mem r h1' h4
      have := hf.pos_mem t (i := i - tot r) (m := size t) (by omega) (by omega) (two_len_le t)
      omega
    · have := hf.pos_inj t (i := i - tot r) (i' := i' - tot r) (by omega) (by omega) (by omega)
      omega

/-- Two normal forms with the same effect are equal. -/
theorem Meth.uniq (hf : Meth f) (hl : LastEq f) : ∀ r r' : List (List ℕ), (∀ u ∈ r, Good u) →
    (∀ u ∈ r', Good u) → tot r = tot r' → (∀ i, 1 ≤ i → i ≤ tot r → op f r i = op f r' i) →
    r = r' := by
  intro r
  induction r with
  | nil =>
    rintro (_ | ⟨t', r'⟩) _ _ h _
    · rfl
    · have := size_pos t'
      simp only [tot] at h
      omega
  | cons t r ih =>
    rintro (_ | ⟨t', r'⟩) h1 h1' h2 h3
    · have := size_pos t
      simp only [tot] at h2
      omega
    have g := h1 t (by simp)
    have g' := h1' t' (by simp)
    have gr : ∀ u ∈ r, Good u := fun u hu => h1 u (by simp [hu])
    have gr' : ∀ u ∈ r', Good u := fun u hu => h1' u (by simp [hu])
    have hs := hl t r t' r' g g' gr gr' h2 h3
    have hr : tot r = tot r' := by simp only [tot] at h2; omega
    have hlen := g.len g' hs
    have ht : t = t' := by
      refine hf.block_inj t t' hlen g.1 g'.1 g.2.2 g'.2.2 fun i hi1 hi2 => ?_
      have := h3 (tot r + i) (by omega) (by have := two_len_le t; simp only [tot]; omega)
      simp only [op, ← hr] at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      simpa using this
    rw [ht, ih r' gr gr' hr fun i hi1 hi2 => ?_]
    have := h3 i hi1 (by simp only [tot]; omega)
    simp only [op, ← hr] at this
    rwa [ite_eq_left hi2, ite_eq_left hi2] at this

end

end ShQ
