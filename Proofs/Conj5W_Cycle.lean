import Proofs.Conj3W_Cycle
import Proofs.Conj5W_Graph

namespace Leaper
open SimpleGraph Finset

variable {d r : ℕ}

theorem w5_cycle (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : w5Edges d r) : IsTour (w5Graph d r) E ↔ w5Two d r E ∧ w5Mono d r E :=
  w3_cycle_iff (n := w5N d r) (by unfold w5N; omega) (w5Graph d r) E

#print axioms w5_cycle
end Leaper
