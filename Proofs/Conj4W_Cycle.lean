import Proofs.Conj3W_Cycle
import Proofs.Conj4W_Graph

namespace Leaper
open SimpleGraph Finset

variable {d r : ℕ}

theorem w4_cycle (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : w4Edges d r) : IsTour (w4Graph d r) E ↔ w4Two d r E ∧ w4Mono d r E :=
  w3_cycle_iff (n := w4N d r) (by unfold w4N; omega) (w4Graph d r) E

#print axioms w4_cycle
end Leaper
