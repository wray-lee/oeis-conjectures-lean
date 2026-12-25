import Proofs.BetaTreeMain

/-! Axiom check for Conjecture 17 of arXiv:1210.3219. -/

open BetaTree BetaTree.Tree

-- The tree with labels 2 - 1 - 0 (a path) and the irreducible tree with labels 1 - 0 - 0.
example : IsBeta (node nil 1 (node nil 0 nil)) ∧ root (node nil 1 (node nil 0 nil)) = 2 ∧
    rzero (node nil 1 (node nil 0 nil)) = 1 ∧ rmod (node nil 1 (node nil 0 nil)) = 1 := by
  simp [IsBeta, root, rzero, rmod, childSum]
example : IsBeta (node nil 0 (node nil 0 nil)) ∧ root (node nil 0 (node nil 0 nil)) = 1 ∧
    rzero (node nil 0 (node nil 0 nil)) = 2 ∧ rmod (node nil 0 (node nil 0 nil)) = 2 := by
  simp [IsBeta, root, rzero, rmod, childSum]
example : ¬ IsBeta (node nil 1 nil) := by simp [IsBeta, root]

#check @conjecture17
#check @rzero_sub_symm
#print axioms conjecture17
#print axioms rzero_sub_symm
#print axioms root_rmod
#print axioms mem_B
