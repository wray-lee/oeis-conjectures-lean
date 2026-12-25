import Proofs.GrMain
import Proofs.GrDex

/-! Axiom audit for the package on the greedy Tamari posets. -/

#check @Greedy.greedy_joinSemilattice
#check @Dexter.greedy_anti_iso_dexter
#print axioms Greedy.greedy_joinSemilattice
#print axioms Greedy.gtam_iff
#print axioms Dexter.greedy_anti_iso_dexter
#print axioms Dexter.greedyLE_iff_dexterLE_sym
#print axioms Dexter.sym_add_nest

open Greedy S in
/-- The rotation `E N E ↦ N E E` for `ν = E N E` and `δ₁ = 1`. -/
example : Rot (fun _ => 1) [E, N, E] [N, E, E] :=
  ⟨[], [N, E], [], rfl, rfl, run_of_fit (by simp [Fit]), by simp⟩
