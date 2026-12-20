import Proofs.ConjAW_ReturnT

namespace ConjAW

/-!
Return theorem for general A (corresponding to `w5_return`):
`z.sum + y.sum = 6`; starting sum 2 occurs only for short segments
with second mask 0; starting sum 3 forces an all-ones cut column.
For general A the total-sum constant is still 6 (the total-degree
recursion is independent of A), and the all-ones middle segment
ends after dropping the last A-2 steps, at offset `L-(A-2)` (at
A=5, the triple dropLast). The proof merges the short-segment
return `retShortW` (`ConjAW_ReturnF`) and the long-segment return
`retLongW` (`ConjAW_ReturnT`).
-/

theorem returnW {A : ℕ} (hA : 2 ≤ A) {big : Bool} {z y ms : List ℕ}
    (hz : endsW A z) (hy : endsW A y)
    (h : runW (segSpecs A big) z ms y) :
    z.sum + y.sum = 6 ∧
    (z.sum = 2 → big = false ∧ ms[1]? = some 0) ∧
    (z.sum = 3 → runW ((segSpecs A big).take ((segSpecs A big).length - (A - 2)))
      z (ms.take ((segSpecs A big).length - (A - 2))) (onesW A)) := by
  cases big with
  | false =>
    have hS := retShortW hA hz hy h
    exact ⟨hS.1, fun hs => ⟨rfl, hS.2.1 hs⟩, hS.2.2⟩
  | true =>
    have hL := retLongW hA hz hy h
    refine ⟨hL.1, fun hs => ?_, hL.2.2⟩
    exact (hL.2.1 hs).elim

#print axioms returnW
end ConjAW
