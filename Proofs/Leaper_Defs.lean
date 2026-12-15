import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Lattice.Nat

/-!
# Beluhov Conjecture 2 exception families: definitions

Source: Beluhov, Advances in Combinatorics 2022:4. The projection graph, the tour
predicate, and the threshold value `muVar` are defined as in Sections 1 to 3 and
Section 10 of Beluhov's paper. All proofs in this repository are
complete; there is no `sorry` anywhere in these modules.
-/

namespace Leaper

open SimpleGraph

/-- The projection graph `Pi(a, b, n)`: vertices `Fin n`, adjacent iff distinct and the
difference is `a` or `b` (Section 3 of Beluhov's paper, with `I = [0, n-1]`). Written with pure
addition `u.val + a = v.val` to avoid truncated subtraction; `SimpleGraph.fromRel`
symmetrizes and forces irreflexivity. -/
def piGraph (a b n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val + a = v.val ∨ u.val + b = v.val

/-- `IsTour G E`: `E` is the edge set of a tour of `G`, i.e. there is a start vertex `v`
and a closed Hamiltonian walk `p : G.Walk v v` with `p.edges.toFinset = E`. Any tour
edge set forces `n ≥ 3` via `Walk.IsCycle.three_le_length`, matching the paper's
exclusion of degenerate cycles on at most two cells (introduction of Beluhov's paper). -/
def IsTour {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ p.edges.toFinset = E

/-- `muVar a b`: the least positive integer `n` such that `piGraph a b n` has two
distinct tours (as edge sets), or `⊤` if none (Conjecture 2 of Beluhov). The set only
collects finite values `↑n`; `n ≤ 2` never contributes since no tour exists there. -/
noncomputable def muVar (a b : ℕ) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ n : ℕ, x = n ∧ ∃ E₁ E₂ : Finset (Sym2 (Fin n)),
    IsTour (piGraph a b n) E₁ ∧ IsTour (piGraph a b n) E₂ ∧ E₁ ≠ E₂}

/-- Adjacency in `piGraph`, unfolded once and for all: `u ≠ v` and one of the four
addition equations holds. The proof is a one-step
rewrite of `SimpleGraph.fromRel_adj`. -/
theorem piGraph_adj {a b n : ℕ} {u v : Fin n} :
    (piGraph a b n).Adj u v ↔ u ≠ v ∧
      (u.val + a = v.val ∨ v.val + a = u.val ∨ u.val + b = v.val ∨ v.val + b = u.val) := by
  rw [piGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨hne, h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
  · rintro ⟨hne, h | h | h | h⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr h)⟩
    · exact ⟨hne, Or.inr (Or.inr h)⟩

end Leaper
