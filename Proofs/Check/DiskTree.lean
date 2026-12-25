import Proofs.DiskTreeMain

/-! Axiom check for Conjecture 4.3 of arXiv:2011.11302. -/

open DiskTree DiskTree.Tree

/-- A di-sk tree with three nodes: the root `⊕`, its left child `⊕`, and the right child `⊖` of the
latter. -/
def sample : Tree := node (node nil true (node nil false nil)) true nil
example : IsDisk sample := by simp [sample, IsDisk]
example : ¬ IsDisk (node nil true (node nil true nil)) := by simp [IsDisk]
example : sample.inorder = [true, false, true] := rfl
example : sample.rinorder = [true, false, true] := rfl
example : sample.postorder = [false, true, true] := rfl
example : sample.rpostorder = [false, true, true] := rfl
example : sample.iop = 1 ∧ sample.riop = 1 ∧ sample.pop = 0 ∧ sample.rpop = 0 ∧ sample.omi = 1 := by
  decide
-- The numbers of di-sk trees are the large Schröder numbers.
example : (D 1).card = 2 ∧ (D 2).card = 6 ∧ (D 3).card = 22 := by decide +kernel

#check @omi_riop_rpop
#check @omi_iop_rpop
#check @riop_pop
#check @riop_rpop_formula
#check @iop_rpop_formula
#check @riop_pop_formula
#print axioms omi_riop_rpop
#print axioms omi_iop_rpop
#print axioms riop_pop
#print axioms riop_rpop_formula
#print axioms iop_rpop_formula
#print axioms riop_pop_formula
#print axioms mem_D
