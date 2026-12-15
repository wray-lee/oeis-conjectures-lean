import Proofs.Leaper_Row1
import Proofs.Leaper_OneTwo
import Proofs.Leaper_DiagThresh
import Proofs.Leaper_Diag2
import Mathlib.Tactic.IntervalCases

/-!
# Main theorems

The four theorem statements below are Conjecture 2 of Beluhov, restricted to
its three exception families. Each is assembled from the lemmas of the upstream
modules; every proof is complete and there is no `sorry` in these modules.
The conjunction `muVar_exceptions` collects the four theorems.
-/

namespace Leaper

/-- Lemma 4 of Beluhov: `Pi(1,2,n)` has a unique tour for `n ≥ 3`,
hence `muVar 1 2 = ∞`. Conjecture 2 exception family (a). -/
theorem muVar_one_two : muVar 1 2 = ⊤ :=
  muVar_one_two_proof

/-- Conjecture 2 exception family (b): `a = 1`, odd `b ≥ 3` gives `muVar 1 b = 2b`. -/
theorem muVar_one_odd (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    muVar 1 b = ((2 * b : ℕ) : WithTop ℕ) :=
  muVar_one_odd_aux b hb hodd

/-- Row `a = 1`, even `b ≥ 4`: `muVar 1 b = 2b + 2` (the generic formula `2(a+b)`
at `a = 1`). -/
theorem muVar_one_even (b : ℕ) (hb : 4 ≤ b) (heven : Even b) :
    muVar 1 b = ((2 * b + 2 : ℕ) : WithTop ℕ) :=
  muVar_one_even_aux b hb heven

/-- Conjecture 2 exception family (c): `b = a + 1`, `a ≥ 2` gives
`muVar a (a + 1) = 3(2a + 1)`. The case split `a = 2` vs `a ≥ 3` is the
`Leaper_Diag2` / `Leaper_DiagThresh` split. -/
theorem muVar_self_add_one (a : ℕ) (ha : 2 ≤ a) :
    muVar a (a + 1) = ((3 * (2 * a + 1) : ℕ) : WithTop ℕ) := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    exact muVar_two_three_aux
  · exact muVar_diag_aux a h

/-- The conjunction of the four theorems: the whole row `a = 1`
(`b = 2`, odd `b ≥ 3`, even `b ≥ 4`) plus the diagonal family (c) `b = a + 1`
(`a ≥ 2`). -/
theorem muVar_exceptions :
    muVar 1 2 = ⊤ ∧
    (∀ b : ℕ, 3 ≤ b → Odd b → muVar 1 b = ((2 * b : ℕ) : WithTop ℕ)) ∧
    (∀ b : ℕ, 4 ≤ b → Even b →
      muVar 1 b = ((2 * b + 2 : ℕ) : WithTop ℕ)) ∧
    (∀ a : ℕ, 2 ≤ a →
      muVar a (a + 1) = ((3 * (2 * a + 1) : ℕ) : WithTop ℕ)) :=
  ⟨muVar_one_two, muVar_one_odd, muVar_one_even, muVar_self_add_one⟩

end Leaper
