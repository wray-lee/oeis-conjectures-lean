import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Three-row rectangular standard Young tableaux as ballot words

A standard Young tableau of shape `(n,n,n)` is recorded by the word whose `i`-th letter
is the row containing `i`.  `adj r s w` is the number of positions where the letter `r`
is immediately followed by the letter `s`.
-/

namespace ThreeRow

/-- The three rows. -/
inductive Row | one | two | three
  deriving DecidableEq

open Row

instance : Fintype Row := ⟨{one, two, three}, by intro x; cases x <;> decide⟩

/-- Number of adjacent pairs `r s` in a word. -/
def adj (r s : Row) : List Row → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => (if x = r ∧ y = s then 1 else 0) + adj r s (y :: l)

/-- Ballot words with `n` letters of each kind. -/
def IsBallot (n : ℕ) (w : List Row) : Prop :=
  w.count one = n ∧ w.count two = n ∧ w.count three = n ∧
    ∀ u, u <+: w → u.count two ≤ u.count one ∧ u.count three ≤ u.count two

/-- Indicator that a word starts with a given letter. -/
def hd (s : Row) : List Row → ℕ
  | [] => 0
  | x :: _ => if x = s then 1 else 0

@[simp] theorem adj_nil (r s : Row) : adj r s [] = 0 := rfl

theorem adj_cons (r s x : Row) (l : List Row) :
    adj r s (x :: l) = (if x = r then hd s l else 0) + adj r s l := by
  cases l with
  | nil => simp [adj, hd]
  | cons y l => by_cases h : x = r <;> simp [adj, hd, h]

theorem hd_append (s z : Row) (x y : List Row) : hd s ((x ++ [z]) ++ y) = hd s (x ++ [z]) := by
  cases x <;> simp [hd]

theorem adj_append (r s z : Row) (x y : List Row) :
    adj r s ((x ++ [z]) ++ y) =
      adj r s (x ++ [z]) + (if z = r then hd s y else 0) + adj r s y := by
  induction x with
  | nil => simp [adj_cons, hd]
  | cons a x ih =>
    have h := hd_append s z x y
    simp only [List.cons_append, adj_cons] at ih ⊢
    rw [ih, h]; omega

theorem adj_reverse (r s : Row) (w : List Row) : adj r s w.reverse = adj s r w := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [adj]
    | cons y l =>
      have h := adj_append r s y l.reverse [x]
      rw [List.reverse_cons, List.reverse_cons, h, ← List.reverse_cons, ih]
      by_cases h1 : y = r <;> by_cases h2 : x = s <;> simp [adj, hd, h1, h2] <;> omega

/-- The exchange of the first and the third row. -/
def comp : Row → Row
  | one => three
  | two => two
  | three => one

@[simp] theorem comp_comp (r : Row) : comp (comp r) = r := by cases r <;> rfl

theorem comp_inj {r s : Row} : comp r = comp s ↔ r = s := by cases r <;> cases s <;> decide

theorem adj_map_comp (r s : Row) (w : List Row) :
    adj r s (w.map comp) = adj (comp r) (comp s) w := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [adj]
    | cons y l =>
      simp only [List.map_cons, adj] at ih ⊢
      rw [ih]
      have h : ∀ a b, comp a = b ↔ a = comp b := by
        intro a b; cases a <;> cases b <;> decide
      simp [h]

/-- Recursive ballot condition for a word continuing a word with excess `e` of ones over
twos and excess `d` of twos over threes. -/
def Bal : ℕ → ℕ → List Row → Prop
  | e, d, [] => e = 0 ∧ d = 0
  | e, d, one :: w => Bal (e + 1) d w
  | e, d, two :: w => ∃ e', e = e' + 1 ∧ Bal e' (d + 1) w
  | e, d, three :: w => ∃ d', d = d' + 1 ∧ Bal e d' w

theorem bal_iff (w : List Row) : ∀ e d, Bal e d w ↔
    (w.count one + e = w.count two ∧ w.count two + d = w.count three ∧
      ∀ u, u <+: w → u.count two ≤ u.count one + e ∧ u.count three ≤ u.count two + d) := by
  induction w with
  | nil =>
    intro e d
    simp only [Bal, List.count_nil, List.prefix_nil]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨h1, h2, -⟩; omega
  | cons x w ih =>
    intro e d
    have key : ∀ Q : List Row → Prop, (∀ u, u <+: x :: w → Q u) ↔
        (Q [] ∧ ∀ u, u <+: w → Q (x :: u)) := by
      intro Q
      constructor
      · intro h
        exact ⟨h _ (List.nil_prefix), fun u hu => h _ (List.cons_prefix_cons.2 ⟨rfl, hu⟩)⟩
      · rintro ⟨h0, h1⟩ u hu
        cases u with
        | nil => exact h0
        | cons y u =>
          obtain ⟨e, hu'⟩ := List.cons_prefix_cons.1 hu
          rw [e]
          exact h1 u hu'
    rw [key]
    cases x with
    | one =>
      simp only [Bal, ih]
      simp
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, fun u hu => ⟨by have := (h3 u hu).1; omega, (h3 u hu).2⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, fun u hu => ⟨by have := (h3 u hu).1; omega, (h3 u hu).2⟩⟩
    | two =>
      simp only [Bal, ih]
      simp
      constructor
      · rintro ⟨e', rfl, h1, h2, h3⟩
        exact ⟨by omega, by omega,
          fun u hu => ⟨by have := (h3 u hu).1; omega, by have := (h3 u hu).2; omega⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have h0 := (h3 [] List.nil_prefix).1
        simp at h0
        refine ⟨e - 1, by omega, by omega, by omega, fun u hu => ⟨?_, ?_⟩⟩
        · have := (h3 u hu).1; omega
        · have := (h3 u hu).2; omega
    | three =>
      simp only [Bal, ih]
      simp
      constructor
      · rintro ⟨d', rfl, h1, h2, h3⟩
        exact ⟨by omega, by omega,
          fun u hu => ⟨(h3 u hu).1, by have := (h3 u hu).2; omega⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have h0 := (h3 [] List.nil_prefix).2
        simp at h0
        refine ⟨d - 1, by omega, by omega, by omega, fun u hu => ⟨(h3 u hu).1, ?_⟩⟩
        have := (h3 u hu).2; omega

theorem isBallot_iff (n : ℕ) (w : List Row) :
    IsBallot n w ↔ (w.count one = n ∧ Bal 0 0 w) := by
  rw [bal_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by omega, fun u hu => by simpa using h4 u hu⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by omega, fun u hu => by simpa using h4 u hu⟩

end ThreeRow
