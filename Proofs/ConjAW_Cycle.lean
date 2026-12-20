import Proofs.ConjAW_Graph
import Proofs.Conj3W_Cycle

namespace ConjAW

/-!
Cycle criterion for arbitrary `A`, via `w3_cycle_iff` from
`Conj3W_Cycle`; the hypothesis to reprove here is the vertex-count
lower bound (`nVert_ge_three`). A tour is equivalent to a two-factor
whose edges are monochromatic.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

/-- Tour criterion: if `2 < d`, `0 < r < d`, and `Nat.Coprime r d`, then
`IsTour` holds if and only if the edge set is a two-factor and monochromatic. -/
theorem cycleW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : edgesW A d r) : Leaper.IsTour (graphW A d r) E ↔ twoW A d r E ∧ monoW A d r E :=
  w3_cycle_iff (n := nVert A d r) (nVert_ge_three hA hd hr) (graphW A d r) E

#print axioms cycleW
end ConjAW
