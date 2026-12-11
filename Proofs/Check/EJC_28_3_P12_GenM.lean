import Proofs.EJC_28_3_P12_GenM_Main

/-! Axiom checks for the zero-digit closed form at `m = k * b^j` with
`gcd(k, b) = 1` (theorem G).
Build with `lake build Proofs.Check.EJC_28_3_P12_GenM`. -/

#print axioms EJC28P12.sc_general_zero_digit
#print axioms EJC28P12.bp_base_sc
#print axioms EJC28P12.bp_sc_step_zero
#print axioms EJC28P12.bp_sc_step_ne
#print axioms EJC28P12.bp_extraG_succ_zero
