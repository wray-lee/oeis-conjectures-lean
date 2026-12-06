import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix

/-!
# Definitions for Problem 52

This module defines the m-bonacci morphism, finite words h_n, the pointwise
infinite word, factors, occurrence counting, closed words, and (closed)
c-factorization predicates from proof-main.md.
-/

namespace MBonacciCC

/-- The m-bonacci morphism: a ↦ 0(a+1) for a+1 < m, and m-1 ↦ 0. -/
def phi (m : ℕ) (a : ℕ) : List ℕ := if a + 1 < m then [0, a + 1] else [0]

def subst (m : ℕ) (w : List ℕ) : List ℕ := w.flatMap (phi m)

/-- Finite m-bonacci words h_n = φ^n(0). -/
def h (m : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => subst m (h m n)

/-- The infinite m-bonacci word, letter by letter (|h_{i+1}| > i). -/
def hw (m : ℕ) (i : ℕ) : ℕ := (h m (i + 1)).getD i 0

/-- The factor of length L at position j. -/
def fac (m : ℕ) (j L : ℕ) : List ℕ := (List.range L).map (fun t => hw m (j + t))

/-- Number of occurrences of x in w. -/
def occ (x w : List ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter (fun j => (w.drop j).take x.length = x ∧ x.length + j ≤ w.length)).length

def IsClosed (w : List ℕ) : Prop :=
  w.length = 1 ∨ ∃ x : List ℕ, x ≠ [] ∧ x <+: w ∧ x <:+ w ∧ occ x w = 2

/-- The factor of length L at p has an earlier occurrence (overlap allowed). -/
def Earlier (m p L : ℕ) : Prop := ∃ j < p, fac m j L = fac m p L

/-- Crochemore step at position p with length L. -/
def CStep (m p L : ℕ) : Prop :=
  0 < L ∧ (Earlier m p L ∨ (L = 1 ∧ ¬ Earlier m p 1)) ∧ ¬ Earlier m p (L + 1)

/-- Closed Crochemore step at position p with length L. -/
def ClosedCStep (m p L : ℕ) : Prop :=
  0 < L ∧ ((Earlier m p L ∧ IsClosed (fac m p L)) ∨ (L = 1 ∧ ∀ L', 0 < L' → ¬ (Earlier m p L' ∧ IsClosed (fac m p L')))) ∧
    ∀ L', L < L' → ¬ (Earlier m p L' ∧ IsClosed (fac m p L'))

/-- P is a (closed) c-factorization: boundaries P 0 = 0 < P 1 < ⋯. -/
def IsCFact (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i, P i < P (i + 1) ∧ CStep m (P i) (P (i + 1) - P i)
def IsClosedCFact (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i, P i < P (i + 1) ∧ ClosedCStep m (P i) (P (i + 1) - P i)

theorem phi_pos (m a : ℕ) : 0 < (phi m a).length := by
  by_cases ha : a + 1 < m <;> simp [phi, ha]

end MBonacciCC
