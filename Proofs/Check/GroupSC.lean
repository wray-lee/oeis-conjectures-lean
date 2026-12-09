import Proofs.GroupSC_Int
import Proofs.GroupSC_Iter
import Proofs.GroupSC_AlignedLow

/-! Axiom checks for `Proofs.GroupSC_*`. Build with `lake build Proofs.Check.GroupSC`. -/

#print axioms GroupSC.sc_LG_empty
#print axioms GroupSC.sc_LG_t1
#print axioms GroupSC.sc_LG_coset
#print axioms GroupSC.sc_LG_singleton
#print axioms GroupSC.sc_LG_aligned
#print axioms GroupSC.sc_LG_mul_base
#print axioms GroupSC.sc_LG_mul_pow
#print axioms GroupSC.sc_weighted
#print axioms GroupSC.sc_eq_of_group
#print axioms GroupSC.sc_mul_base_of_group
