import Proofs.PermSC_Iter
import Proofs.PermSC_ZLower
import Proofs.PermSC_Bridge

/-! Axiom checks for `Proofs.PermSC_*`. Build with `lake build Proofs.Check.PermSC`. -/

#print axioms PermSC.sc_LP_aligned
#print axioms PermSC.sc_LP_mul_base
#print axioms PermSC.sc_LP_mul_pow
#print axioms PermSC.sc_LP_mul_base_step
#print axioms PermSC.sc_LG_aligned_via_perm
#print axioms PermSC.accSC_LG_one
#print axioms PermSC.sc_LP_coprime
