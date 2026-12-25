import Proofs.StackBMain

/-!
# Checks for the type-B stack-sorting result

The orbit `82345671 ↦ 28345617 ↦ 23845167` from Theorem 7.2 of arXiv:2104.03215, evaluated in
the kernel from the definitions, and the axioms of the main theorems.
-/

namespace StackB.Check

example : List.ofFn (sBf 4 ![4, -3, -2, -1]) = [-3, 4, -2, -1] := by decide +kernel

example : List.ofFn (sBf 4 ![-3, 4, -2, -1]) = [-3, -2, 4, -1] := by decide +kernel

#check @even_card_fiber
#check @card_fiber_ne_one
#print axioms even_card_fiber
#print axioms card_fiber_ne_one

end StackB.Check
