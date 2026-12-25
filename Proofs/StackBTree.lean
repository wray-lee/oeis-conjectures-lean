import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Order
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic

/-!
# Increasing binary trees and the child-swapping involution

A list of distinct integers is the in-order reading of a unique binary tree whose labels
increase away from the root.  The preorder reading of that tree is the (min-rooted) West
stack-sorting map.  On trees with a positive even number of nodes, `hop` swaps the two
children of one node with exactly one child; this is an involution without fixed points and
preserves the preorder reading.
-/

namespace StackB

/-- Binary plane trees with integer labels. -/
inductive T
  | nil : T
  | node : T → ℤ → T → T
deriving DecidableEq

namespace T

/-- In-order reading. -/
def ino : T → List ℤ
  | nil => []
  | node l a r => ino l ++ a :: ino r

/-- Preorder reading. -/
def pre : T → List ℤ
  | nil => []
  | node l a r => a :: (pre l ++ pre r)

/-- Number of nodes. -/
def size : T → ℕ
  | nil => 0
  | node l _ r => size l + 1 + size r

/-- Labels increase away from the root. -/
def Heap : T → Prop
  | nil => True
  | node l a r => (∀ x ∈ ino l, a < x) ∧ (∀ x ∈ ino r, a < x) ∧ Heap l ∧ Heap r

lemma length_ino : ∀ t : T, (ino t).length = size t
  | nil => rfl
  | node l a r => by simp [ino, size, length_ino l, length_ino r]; omega

lemma pre_perm : ∀ t : T, (pre t).Perm (ino t)
  | nil => List.Perm.refl _
  | node l a r => by
    simp only [pre, ino]
    exact (((pre_perm l).append (pre_perm r)).cons a).trans List.perm_middle.symm

lemma size_eq_zero {t : T} : size t = 0 ↔ t = nil := by
  cases t with
  | nil => simp [size]
  | node l a r => simp [size]

/-- Two factorizations around the minimum coincide. -/
lemma split_unique {A A' B B' : List ℤ} {a a' : ℤ} (h : A ++ a :: B = A' ++ a' :: B')
    (hA : ∀ x ∈ A, a < x) (hB : ∀ x ∈ B, a < x) (hA' : ∀ x ∈ A', a' < x)
    (hB' : ∀ x ∈ B', a' < x) : A = A' ∧ a = a' ∧ B = B' := by
  have ha : a = a' := by
    have h1 : a ∈ A' ++ a' :: B' := by rw [← h]; simp
    have h2 : a' ∈ A ++ a :: B := by rw [h]; simp
    simp only [List.mem_append, List.mem_cons] at h1 h2
    rcases h1 with h1 | h1 | h1
    · have := hA' _ h1
      rcases h2 with h2 | h2 | h2
      · have := hA _ h2; omega
      · omega
      · have := hB _ h2; omega
    · exact h1
    · have := hB' _ h1
      rcases h2 with h2 | h2 | h2
      · have := hA _ h2; omega
      · omega
      · have := hB _ h2; omega
  subst ha
  have key : ∀ (A A' : List ℤ), (∀ x ∈ A, a < x) → (∀ x ∈ A', a < x) →
      A ++ a :: B = A' ++ a :: B' → A = A' ∧ B = B' := by
    intro A
    induction A with
    | nil =>
      intro A' _ h2 h
      cases A' with
      | nil => simpa using h
      | cons x t =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        have := h2 x (by simp); omega
    | cons y s ih =>
      intro A' h1 h2 h
      cases A' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        have := h1 y (by simp); omega
      | cons x t =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h3, h4⟩ := ih t (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) h.2
        exact ⟨by rw [h.1, h3], h4⟩
  obtain ⟨h1, h2⟩ := key A A' hA hA' h
  exact ⟨h1, rfl, h2⟩

lemma ino_inj : ∀ {t t' : T}, Heap t → Heap t' → ino t = ino t' → t = t'
  | nil, nil, _, _, _ => rfl
  | nil, node l a r, _, _, h => by simp [ino] at h
  | node l a r, nil, _, _, h => by simp [ino] at h
  | node l a r, node l' a' r', h1, h2, h => by
    obtain ⟨e1, e2, e3⟩ := split_unique h h1.1 h1.2.1 h2.1 h2.2.1
    rw [ino_inj h1.2.2.1 h2.2.2.1 e1, e2, ino_inj h1.2.2.2 h2.2.2.2 e3]

/-- A nonempty list of distinct integers splits at its minimum. -/
lemma exists_split {L : List ℤ} (hne : L ≠ []) (hd : L.Nodup) :
    ∃ A a B, L = A ++ a :: B ∧ (∀ x ∈ A, a < x) ∧ ∀ x ∈ B, a < x := by
  obtain ⟨a, ha, hmin⟩ := L.toFinset.exists_min_image id
    (by simpa [List.toFinset_nonempty_iff] using hne)
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
  have hd' := List.nodup_middle.mp hd
  rw [List.nodup_cons] at hd'
  have hlt : ∀ x ∈ A ++ B, a < x := by
    intro x hx
    have h1 : a ≤ x := hmin x (by
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢; tauto)
    have h2 : x ≠ a := fun e => hd'.1 (e ▸ hx)
    omega
  exact ⟨A, a, B, rfl, fun x hx => hlt x (by simp [hx]), fun x hx => hlt x (by simp [hx])⟩

lemma exists_heap : ∀ (k : ℕ) (L : List ℤ), L.length ≤ k → L.Nodup → ∃ t, Heap t ∧ ino t = L := by
  intro k
  induction k with
  | zero =>
    intro L hL _
    exact ⟨nil, trivial, by simp at hL; simp [ino, hL]⟩
  | succ k ih =>
    intro L hL hd
    by_cases hne : L = []
    · exact ⟨nil, trivial, by simp [ino, hne]⟩
    obtain ⟨A, a, B, rfl, hA, hB⟩ := exists_split hne hd
    simp only [List.length_append, List.length_cons] at hL
    have hd1 := List.nodup_append.mp hd
    obtain ⟨l, hl, hl'⟩ := ih A (by omega) hd1.1
    obtain ⟨r, hr, hr'⟩ := ih B (by omega) (List.nodup_cons.mp hd1.2.1).2
    exact ⟨node l a r, ⟨by rwa [hl'], by rwa [hr'], hl, hr⟩, by simp [ino, hl', hr']⟩

/-- Swap the children of one node having exactly one child. -/
def hop : T → T
  | nil => nil
  | node l a r =>
    if Even (size l) ∧ l ≠ nil then node (hop l) a r
    else if Even (size r) ∧ r ≠ nil then node l a (hop r)
    else node r a l

lemma hop_perm : ∀ t : T, (ino (hop t)).Perm (ino t)
  | nil => List.Perm.refl _
  | node l a r => by
    unfold hop
    split_ifs
    · exact (hop_perm l).append_right _
    · exact ((hop_perm r).cons a).append_left _
    · simp only [ino]
      refine List.perm_middle.trans (List.Perm.trans ?_ List.perm_middle.symm)
      exact List.perm_append_comm.cons a

lemma size_hop (t : T) : size (hop t) = size t := by
  rw [← length_ino, ← length_ino, (hop_perm t).length_eq]

lemma hop_ne_nil {t : T} (h : t ≠ nil) : hop t ≠ nil := by
  rw [Ne, ← size_eq_zero, size_hop, size_eq_zero]; exact h

lemma heap_hop : ∀ {t : T}, Heap t → Heap (hop t)
  | nil, _ => trivial
  | node l a r, ⟨h1, h2, h3, h4⟩ => by
    unfold hop
    split_ifs
    · exact ⟨fun x hx => h1 x ((hop_perm l).mem_iff.mp hx), h2, heap_hop h3, h4⟩
    · exact ⟨h1, fun x hx => h2 x ((hop_perm r).mem_iff.mp hx), h3, heap_hop h4⟩
    · exact ⟨h2, h1, h4, h3⟩

/-- In the last case of `hop` one of the two children is empty. -/
lemma nil_of_even {l r : T} {a : ℤ} (h : Even (size (node l a r)))
    (h1 : ¬ (Even (size l) ∧ l ≠ nil)) (h2 : ¬ (Even (size r) ∧ r ≠ nil)) :
    (l = nil ∧ r ≠ nil) ∨ (l ≠ nil ∧ r = nil) := by
  by_cases hl : l = nil
  · left
    refine ⟨hl, fun hr => ?_⟩
    subst hl; subst hr
    simp [size] at h
  · right
    refine ⟨hl, ?_⟩
    by_contra hr
    have h3 : ¬ Even (size l) := fun e => h1 ⟨e, hl⟩
    have h4 : ¬ Even (size r) := fun e => h2 ⟨e, hr⟩
    simp only [size] at h
    rw [Nat.even_iff] at h h3 h4
    omega

lemma pre_hop : ∀ {t : T}, Even (size t) → pre (hop t) = pre t
  | nil, _ => rfl
  | node l a r, h => by
    unfold hop
    split_ifs with h1 h2
    · simp only [pre, pre_hop h1.1]
    · simp only [pre, pre_hop h2.1]
    · rcases nil_of_even h h1 h2 with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp [pre]

lemma hop_hop : ∀ {t : T}, Even (size t) → hop (hop t) = t
  | nil, _ => rfl
  | node l a r, h => by
    by_cases h1 : Even (size l) ∧ l ≠ nil
    · have e : hop (node l a r) = node (hop l) a r := by rw [hop, if_pos h1]
      rw [e, hop, if_pos ⟨by rw [size_hop]; exact h1.1, hop_ne_nil h1.2⟩, hop_hop h1.1]
    · by_cases h2 : Even (size r) ∧ r ≠ nil
      · have e : hop (node l a r) = node l a (hop r) := by rw [hop, if_neg h1, if_pos h2]
        rw [e, hop, if_neg h1, if_pos ⟨by rw [size_hop]; exact h2.1, hop_ne_nil h2.2⟩,
          hop_hop h2.1]
      · have e : hop (node l a r) = node r a l := by rw [hop, if_neg h1, if_neg h2]
        rw [e, hop, if_neg h2, if_neg h1]

lemma hop_ne : ∀ {t : T}, Even (size t) → t ≠ nil → hop t ≠ t
  | nil, _, h => absurd rfl h
  | node l a r, h, _ => by
    unfold hop
    split_ifs with h1 h2
    · intro e; injection e with e1; exact hop_ne h1.1 h1.2 e1
    · intro e; injection e with _ _ e1; exact hop_ne h2.1 h2.2 e1
    · intro e
      injection e with e1 _ e2
      rcases nil_of_even h h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h4 (e1.trans h3)
      · exact h3 (e1 ▸ h4)

end T

end StackB
