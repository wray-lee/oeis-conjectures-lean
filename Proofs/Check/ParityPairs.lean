import Proofs.ParityPairsMain

/-! Axiom check for Conjectures 11 and 12 of arXiv:0903.2555 and their generalization. -/

open ParityPairs

-- Examples from the source paper.
example : S10 [2, 1, 5, 4, 3, 6] = 1 := by decide
example : S12 [2, 1, 5, 4, 3, 6] = 1 := by decide
example : pre [3, 4, 1, 5, 2] = 2 := by decide

#check @symmetric_iff
#print axioms symmetric_iff
#print axioms card_symm
#print axioms card_symm_mod
#print axioms conjecture11
#print axioms conjecture12
