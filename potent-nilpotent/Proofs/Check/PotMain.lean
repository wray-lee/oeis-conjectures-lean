module

public import Proofs.PotMain

/-!
# Axiom audit for PotMain

Prints the axiom dependency of the four exported theorems of Proofs.PotMain.
Only the standard axioms propext, Classical.choice and Quot.sound may appear.
-/

@[expose] public section

#print axioms PotentNilp.isPotentAddNilpotentOrderLE_matrix_of_jacobson_pow_eq_bot
#print axioms PotentNilp.potentNilpotentBoundConjecture
#print axioms PotentNilp.sharpness_potentNilpotentBound
#print axioms PotentNilp.exists_finite_commRing_charP_prime_pow_not_isPotentAddNilpotentOrderLE
