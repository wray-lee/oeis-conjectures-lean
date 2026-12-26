import PaperLib.Combinatorics.PermutationPattern.ConsecutiveStackSort

/-!
# Fertility recursion for the map SC_213 (Kemeklis, arXiv:2408.05378, Conjecture 4.1)

`Km.ab l = (a, b)`, where `a` counts the preimages of `l` whose second letter is the first
letter of `l`, and `b` those whose second letter is the penultimate letter of `l`.
-/

namespace Km

/-- The recursion with fuel. -/
def abAux : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | k + 1, l =>
    if l.length ≤ 2 then (0, 1) else
      let p0 := l.getD 0 0
      let p1 := l.getD 1 0
      let q := l.getD (l.length - 3) 0
      let s := l.getD (l.length - 2) 0
      let r := l.getD (l.length - 1) 0
      let t := abAux k l.tail
      let i := abAux k l.dropLast
      ((if p0 < p1 ∧ p1 < r then t.1 else 0) + (if p0 < s ∧ s < r then t.2 else 0),
        (if s < p0 ∧ p0 < r then 0 else i.1) + (if s < q ∧ q < r then 0 else i.2))

/-- The two preimage counts. -/
def ab (l : List ℕ) : ℕ × ℕ := abAux l.length l

/-- The number of preimages. -/
def fert (l : List ℕ) : ℕ := (ab l).1 + (ab l).2

example : fert [1, 2, 3, 4, 5] = 8 := by decide
example : fert [3, 1, 2, 4, 5] = 3 := by decide

end Km

