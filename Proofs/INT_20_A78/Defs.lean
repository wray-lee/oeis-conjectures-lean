import Mathlib.Algebra.Polynomial.Derivative

/-!
# INTEGERS 20 (2020) #A78 (W. J. Keith): the polynomials `P_N`

`P N` is defined by the recurrence of the source (§2, proof of Theorem 1):
`P_N = (1 + q^N + q^{2N}) P_{N-1} - (q^N + q^{2N}) P_{N-3}` for `N ≥ 3`, with
`P_0 = 1`, `P_1 = 1 + q + q^2`, `P_2 = (1 + q + q^2)(1 + q^2 + q^4)`.
`Comb.lean` proves that `P N` is the generating function of 3-distinct, 3-flat partitions
with largest part at most `N`, which is the object of the source.
-/

open Polynomial

namespace INT20A78

noncomputable def P : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 1 + X + X ^ 2
  | 2 => (1 + X + X ^ 2) * (1 + X ^ 2 + X ^ 4)
  | n + 3 => (1 + X ^ (n + 3) + X ^ (2 * (n + 3))) * P (n + 2)
      - (X ^ (n + 3) + X ^ (2 * (n + 3))) * P n

lemma P_zero : P 0 = 1 := by rw [P]
lemma P_one : P 1 = 1 + X + X ^ 2 := by rw [P]
lemma P_two : P 2 = (1 + X + X ^ 2) * (1 + X ^ 2 + X ^ 4) := by rw [P]
lemma P_rec (n : ℕ) : P (n + 3) = (1 + X ^ (n + 3) + X ^ (2 * (n + 3))) * P (n + 2)
      - (X ^ (n + 3) + X ^ (2 * (n + 3))) * P n := by rw [P]

/-- `Φ₃ = 1 + q + q²`. -/
noncomputable abbrev Φ3 : ℤ[X] := 1 + X + X ^ 2
/-- `Φ₉ = 1 + q³ + q⁶`. -/
noncomputable abbrev Φ9 : ℤ[X] := 1 + X ^ 3 + X ^ 6

end INT20A78
