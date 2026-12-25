import Proofs.PpMain

/-! Axiom audit for the package on palindrome pairs. -/

#check @PalPair.finite_PP
#check @PalPair.bon_iff
#check @PalPair.exists_directed
#check @PalPair.bon_directed
#print axioms PalPair.finite_PP
#print axioms PalPair.exists_factor
#print axioms PalPair.bon_iff
#print axioms PalPair.bon_not_PP
#print axioms PalPair.exists_directed

open PalPair in
/-- The case `m = 0` is the Tribonacci morphism `0 ↦ 01, 1 ↦ 02, 2 ↦ 0`. -/
example : bonMor 0 [0] = [0, 1] ∧ bonMor 0 [1] = [0, 2] ∧ bonMor 0 [2] = [0] ∧
    (bonMor 0)^[4] [0] = [0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1] := by decide
