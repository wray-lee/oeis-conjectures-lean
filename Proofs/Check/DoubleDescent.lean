import Proofs.DdRatio

/-! Axiom audit for the two conjectures of Zhu on double descents. -/

#check @DoubleDescent.down_up_down_up
#check @DoubleDescent.quotient_pattern
#check @DoubleDescent.quotient_exception
#check @DoubleDescent.dd_eq
#print axioms DoubleDescent.down_up_down_up
#print axioms DoubleDescent.quotient_pattern
#print axioms DoubleDescent.quotient_exception
#print axioms DoubleDescent.dd_eq
#print axioms DoubleDescent.fr_eq
#print axioms DoubleDescent.sign

open DoubleDescent in
/-- Values for five letters, computed from the definition. -/
example : dd 2 5 = 15 ∧ dd 3 5 = 11 ∧ dd 4 5 = 15 := by decide +kernel
