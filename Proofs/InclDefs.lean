import Mathlib.Algebra.Order.Kleene
import Mathlib.Data.Matrix.Mul

/-!
# Powers of matrices over noncommutative inclines: definitions

An incline (Cao, Kim, Roush) is an additively idempotent semiring in which every product is
below each of its factors. A walk is given by its start `i` and the list `l` of later vertices.
-/

namespace Incl

/-- An incline with unit: an idempotent semiring with `a * b ≤ a` and `a * b ≤ b`.
Multiplication is not assumed commutative. -/
class Incline (S : Type*) extends IdemSemiring S where
  mul_le_left' : ∀ a b : S, a * b ≤ a
  mul_le_right' : ∀ a b : S, a * b ≤ b

section Walk
variable {V : Type*}

/-- Last vertex of the walk `i, l`. -/
def wend : V → List V → V
  | i, [] => i
  | _, j :: l => wend j l

/-- Edges of the walk `i, l`, in order. -/
def edges : V → List V → List (V × V)
  | _, [] => []
  | i, j :: l => (i, j) :: edges j l

/-- The walk `i, l'` is a kept subwalk of `i, l`: same end, and its edges form a
(scattered) subsequence of the edges of `i, l`. -/
def Kept (i : V) (l' l : List V) : Prop :=
  wend i l' = wend i l ∧ (edges i l').Sublist (edges i l)

/-- Every walk of length `r` on `V` has a kept subwalk of length `s`. -/
def Shortens (V : Type*) (r s : ℕ) : Prop :=
  ∀ (i : V) (l : List V), l.length = r → ∃ l' : List V, l'.length = s ∧ Kept i l' l

@[simp] theorem wend_nil (i : V) : wend i [] = i := rfl
@[simp] theorem wend_cons (i j : V) (l : List V) : wend i (j :: l) = wend j l := rfl
@[simp] theorem edges_nil (i : V) : edges i [] = [] := rfl
@[simp] theorem edges_cons (i j : V) (l : List V) : edges i (j :: l) = (i, j) :: edges j l := rfl

@[simp] theorem length_edges (i : V) (l : List V) : (edges i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [ih]

theorem wend_append (i : V) (l m : List V) : wend i (l ++ m) = wend (wend i l) m := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [ih]

theorem edges_append (i : V) (l m : List V) :
    edges i (l ++ m) = edges i l ++ edges (wend i l) m := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [ih]

theorem Kept.refl (i : V) (l : List V) : Kept i l l := ⟨rfl, List.Sublist.refl _⟩

theorem Kept.trans {i : V} {a b c : List V} (h : Kept i a b) (h' : Kept i b c) : Kept i a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Kept.append {i : V} {a a' b b' : List V} (h : Kept i a' a)
    (h' : Kept (wend i a) b' b) : Kept i (a' ++ b') (a ++ b) := by
  refine ⟨?_, ?_⟩
  · rw [wend_append, wend_append, h.1, h'.1]
  · rw [edges_append, edges_append, h.1]
    exact h.2.append h'.2

/-- A closed subwalk may be deleted. -/
theorem kept_nil_of_closed {i : V} {l : List V} (h : wend i l = i) : Kept i [] l :=
  ⟨h.symm, List.nil_sublist _⟩

end Walk

/-- `X ^ r ≤ X ^ s` entrywise for all `n × n` matrices over all inclines (with unit). -/
def PowLe (n r s : ℕ) : Prop :=
  ∀ (S : Type) [Incline S] (X : Matrix (Fin n) (Fin n) S) (i j : Fin n),
    (X ^ r) i j ≤ (X ^ s) i j

end Incl
