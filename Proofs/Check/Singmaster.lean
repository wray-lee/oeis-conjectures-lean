import Proofs.Singmaster_27744
import Proofs.Singmaster_Enum

/-! Axiom checks for the Singmaster N(27744) = 2 certificate.
The finite enumeration is a kernel-checked per-layer certificate
(`Singmaster_CertL`..`Cert4`, `Singmaster_EnumGen`); no native evaluation
is used, so every theorem below should depend only on the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset). -/

#print axioms Singmaster.ncard_sol_27744
#print axioms Singmaster.sol_eq_pair
#print axioms Singmaster.coresOf_27744_enum
#print axioms Singmaster.coresOf_complete
#print axioms Singmaster.finishQ_sound
