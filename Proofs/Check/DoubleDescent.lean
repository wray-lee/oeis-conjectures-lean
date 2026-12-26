import Proofs.DdMain

/-! Axiom audit for the Down-Up-Down-Up conjecture on double descents. -/

#check @DoubleDescent.down_up_down_up
#check @DoubleDescent.dd_eq
#print axioms DoubleDescent.down_up_down_up
#print axioms DoubleDescent.dd_eq
#print axioms DoubleDescent.fr_eq
#print axioms DoubleDescent.sign

open DoubleDescent in
/-- Values for five letters, computed from the definition. -/
example : dd 2 5 = 15 ∧ dd 3 5 = 11 ∧ dd 4 5 = 15 := by decide +kernel
