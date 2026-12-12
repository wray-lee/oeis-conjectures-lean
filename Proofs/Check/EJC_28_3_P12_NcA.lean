import Proofs.EJC_28_3_P12_NcA_Main

/-! Axiom checks for the zero-digit closed form at `m = k * b^j` with
`gcd(k, b) > 1` and `bPart b k ∣ b` (theorem H).
Build with `lake build Proofs.Check.EJC_28_3_P12_NcA`. -/

#print axioms EJC28P12.sc_nc_aligned_zero_digit
#print axioms EJC28P12.nc_base_sc
#print axioms EJC28P12.nc_sc_step_ne
#print axioms EJC28P12.nc_sc_step_zero
#print axioms EJC28P12.nc_fail_set_iff
