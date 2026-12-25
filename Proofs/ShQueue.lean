import Proofs.ShRuns
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Range
import Mathlib.Data.List.GetD

/-!
# Pop shuffle queues

The device of S. Dimitrov, *Sorting by shuffling methods and a queue*: a queue whose content may be
rearranged by the permutations of a shuffling method, never twice in a row, and which is emptied by
every pop.
-/

namespace ShQ

/-- The sequence `s` rearranged by the permutation `p`, given in one-line notation. -/
def rearr (p s : List ℕ) : List ℕ := p.map fun k => s.getD (k - 1) 0

/-- A configuration: input, content of the device, output, and whether the last operation was a
shuffle. -/
structure Conf where
  inp : List ℕ
  dev : List ℕ
  out : List ℕ
  shuffled : Bool

/-- One operation of the pop shuffle queue of the shuffling method whose only permutation of size
`m` is `σ m`. -/
inductive Step (σ : ℕ → List ℕ) : Conf → Conf → Prop
  | push (x : ℕ) (s d o : List ℕ) (b : Bool) : Step σ ⟨x :: s, d, o, b⟩ ⟨s, d ++ [x], o, false⟩
  | shuffle (s d o : List ℕ) (h : 2 ≤ d.length) :
      Step σ ⟨s, d, o, false⟩ ⟨s, rearr (σ d.length) d, o, true⟩
  | pop (s d o : List ℕ) (b : Bool) (h : d ≠ []) : Step σ ⟨s, d, o, b⟩ ⟨s, [], o ++ d, false⟩

/-- The input `π` can be sorted by the device. -/
def Sortable (σ : ℕ → List ℕ) (π : List ℕ) : Prop :=
  Relation.ReflTransGen (Step σ) ⟨π, [], [], false⟩ ⟨[], [], List.range' 1 π.length, false⟩

/-- The set of permutations of `1, …, n` that can be sorted. -/
def SortSet (σ : ℕ → List ℕ) (n : ℕ) : Set (List ℕ) :=
  {π | π.Perm (List.range' 1 n) ∧ Sortable σ π}

/-- The effect of a shuffle of `m` cards on positions. -/
def ext (f : ℕ → ℕ → ℕ) (m i : ℕ) : ℕ := if i ≤ 2 * (m / 2) then f (m / 2) i else i

/-- The permutations `σ m` move the cards as described by `f`. -/
def Fits (σ : ℕ → List ℕ) (f : ℕ → ℕ → ℕ) : Prop := ∀ m, 2 ≤ m → (σ m).length = m ∧
  ∀ i, 1 ≤ i → i ≤ m → (σ m)[ext f m i - 1]? = some i

section
variable {f : ℕ → ℕ → ℕ} {σ : ℕ → List ℕ}

lemma op_big (r : List (List ℕ)) {i : ℕ} (h : tot r < i) : op f r i = i := by
  cases r with
  | nil => rfl
  | cons t r =>
    simp only [op, tot] at *
    have := two_len_le t
    rw [ite_eq_right (by omega), pos_big t (by omega)]
    omega

lemma pos_cons (e : ℕ) (t : List ℕ) (i : ℕ) : pos f (e :: t) i =
    if i ≤ 2 * (t.length + 1) then (f (t.length + 1))^[e] (pos f t i) else i := rfl

lemma pos_zero (t : List ℕ) (i : ℕ) : pos f (0 :: t) i = pos f t i := by
  simp only [pos, Function.iterate_zero, id]
  split_ifs
  · rfl
  · rw [pos_big t (by omega)]

/-- Two shuffles of two cards cancel. -/
lemma Meth.fix_last (hf : Meth f) (t : List ℕ) (h : ∀ e ∈ t, e ≤ 2) :
    ∃ t', t'.length = t.length ∧ (∀ e ∈ t', e ≤ 2) ∧ t'.getLast? ≠ some 2 ∧ size t' ≤ size t ∧
      ∀ i, 1 ≤ i → pos f t' i = pos f t i := by
  induction t with
  | nil => exact ⟨[], rfl, by simp, by simp, le_rfl, fun _ _ => rfl⟩
  | cons e t ih =>
    obtain ⟨t', h1, h2, h3, -, h5⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases t with _ | ⟨a, s⟩
    · by_cases he : e = 2
      · subst he
        refine ⟨[0], rfl, by simp, by simp, by simp [size], fun i hi => ?_⟩
        simp only [pos, List.length_nil, Nat.zero_add, Nat.mul_one, Function.iterate_zero, id,
          Function.iterate_succ, Function.comp]
        split_ifs with h6
        · exact (hf.one i hi h6).symm
        · rfl
      · exact ⟨[e], rfl, h, by simpa using he, le_rfl, fun _ _ => rfl⟩
    · rcases t' with _ | ⟨a', s'⟩
      · simp at h1
      · refine ⟨e :: a' :: s', by simp [h1], ?_, by simpa [List.getLast?_cons_cons] using h3, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h x (by simp)
          · exact h2 x hx
        · simp only [size, h1]; exact le_rfl
        · intro i hi
          rw [pos_cons e (a' :: s'), pos_cons e (a :: s), h1, h5 i hi]

/-- Adding a block with `m` cards to a run in normal form. -/
lemma norm_aux (t : List ℕ) (h1 : ∀ e ∈ t, e ≤ 2) (h2 : t.getLast? ≠ some 2) :
    ∀ m, size t ≤ m → ∀ r : List (List ℕ), (∀ u ∈ r, Good u) → ∃ r', (∀ u ∈ r', Good u) ∧
      tot r' = tot r + m ∧
      ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r) := by
  have step : ∀ (t : List ℕ) m, 2 * t.length ≤ m → ∀ r : List (List ℕ),
      (∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + m ∧
        ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r)) →
      ∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + (m + 1) ∧
        ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r) := by
    rintro t m hm r ⟨r', a1, a2, a3⟩
    refine ⟨[] :: r', ?_, by simp only [tot, size]; omega, fun i => ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨by simp, by simp, by simp⟩
      · exact a1 u hu
    · simp only [op]
      split_ifs with b1 b2 b2
      · rw [a3, ite_eq_left b2]
      · rw [a3, ite_eq_right b2]
      · omega
      · rw [pos_big t (by omega)]
        simp only [pos]
        omega
  have all : ∀ (t : List ℕ), (∀ r : List (List ℕ), (∀ u ∈ r, Good u) →
      ∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + size t ∧
        ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r)) →
      ∀ m, size t ≤ m → ∀ r : List (List ℕ), (∀ u ∈ r, Good u) →
      ∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + m ∧
        ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r) := by
    intro t h m hm r hr
    induction m, hm using Nat.le_induction with
    | base => exact h r hr
    | succ m hm ih => exact step t m ((two_len_le t).trans hm) r ih
  have own : ∀ t : List ℕ, Good t → ∀ r : List (List ℕ), (∀ u ∈ r, Good u) →
      ∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + size t ∧
        ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r) := by
    intro t ht r hr
    refine ⟨t :: r, ?_, rfl, fun i => rfl⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ht
    · exact hr u hu
  induction t with
  | nil => exact all [] (own [] ⟨by simp, by simp, by simp⟩)
  | cons e s ih =>
    refine all _ ?_
    by_cases he : e = 0
    · subst he
      obtain ⟨b1, b2⟩ := good_tail h1 h2
      intro r hr
      obtain ⟨r', a1, a2, a3⟩ := ih b1 b2 (size (0 :: s))
        (by rcases s with _ | ⟨a, s⟩
            · simp [size]
            · have := b1 a (by simp)
              simp only [size, List.length_cons]; omega) r hr
      exact ⟨r', a1, a2, fun i => by rw [a3, pos_zero]⟩
    · exact own _ ⟨h1, by simpa using he, h2⟩

lemma Meth.norm (hf : Meth f) (t : List ℕ) (h1 : ∀ e ∈ t, e ≤ 2) {m : ℕ} (hm : size t ≤ m)
    (r : List (List ℕ)) (hr : ∀ u ∈ r, Good u) : ∃ r', (∀ u ∈ r', Good u) ∧ tot r' = tot r + m ∧
      ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r) := by
  obtain ⟨t', a1, a2, a3, a4, a5⟩ := hf.fix_last t h1
  obtain ⟨r', b1, b2, b3⟩ := norm_aux (f := f) t' a2 a3 m (a4.trans hm) r hr
  refine ⟨r', b1, b2, fun i => ?_⟩
  rw [b3]
  split_ifs with h
  · rfl
  · rw [a5 _ (by omega)]

end

end ShQ
