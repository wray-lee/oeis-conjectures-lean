import Proofs.StirIns
import Proofs.PermWord

/-! Axiom audit for the package on the conjectures of Elizalde, Troyka and Zhuang. -/

#check @Stir.conjecture_5_2
#check @Stir.conjecture_5_3
#check @Stir.conjecture_5_4
#check @Stir.conjecture_5_5
#check @Stir.conjecture_5_6
#print axioms Stir.conjecture_5_2
#print axioms Stir.conjecture_5_3
#print axioms Stir.conjecture_5_4
#print axioms Stir.conjecture_5_5
#print axioms Stir.conjecture_5_6

-- The statistics on the words of the paper: `112223444331` has ascent-plateaus at `222` and `444`.
example : Stir.ascPlat [1, 1, 2, 2, 2, 3, 4, 4, 4, 3, 3, 1] = 2 := by decide
example : Stir.leftAscPlat [1, 1, 2, 2, 2, 3, 4, 4, 4, 3, 3, 1] = 3 := by decide
