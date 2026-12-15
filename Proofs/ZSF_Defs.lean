import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Lattice.Nat

/-!
# Zero-sum flow number of three-factor products: definitions

Definitions following Definitions 1.1 to 1.4 of Rashid, Ahmad, Hanif,
Siddiqui and Naeem, Trans. Comb. 9(4) (2020), 181-199. One adjacency
unfolding lemma is proved here directly (`pathG_adj`, `cycleG_adj`,
`completeG_adj`, `catProd_adj`, `strongProd_adj`) by a single
`fromRel_adj` rewrite per unfolding. The statements in `ZSF_Main` are
fully proved, with no `sorry`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- Path graph `P_n`: vertices `Fin n`, adjacent iff the indices differ by one
(the path graph of Rashid et al.). Written with pure addition `u.val + 1 = v.val` to avoid
truncated subtraction on `ℕ`. -/
def pathG (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val + 1 = v.val

/-- Cycle graph `C_m`: vertices `Fin m`, adjacent iff the two points differ by
`±1` modulo `m`. -/
def cycleG (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun u v => u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m)

/-- Complete graph `K_p`: any two distinct vertices are adjacent. -/
def completeG (p : ℕ) : SimpleGraph (Fin p) :=
  SimpleGraph.fromRel fun _ _ => True

/-- "Equal or adjacent in the factor graph". Strong-product coordinates may be
equal or adjacent (Def. 1.4's three clauses). -/
def AdjOrEq {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- Categorical three-factor product `P_n × C_m × K_p`, associated as
`(P × C) × K`: all three coordinates adjacent in their factors (Def. 1.3). -/
def catProd (n m p : ℕ) : SimpleGraph (Fin n × Fin m × Fin p) :=
  SimpleGraph.fromRel fun v w => (pathG n).Adj v.1 w.1 ∧ (cycleG m).Adj v.2.1 w.2.1 ∧
    (completeG p).Adj v.2.2 w.2.2

/-- Strong three-factor product `P_n ⊠ C_m ⊠ K_p`, associated as `(P ⊠ C) ⊠ K`:
vertices distinct and each coordinate equal-or-adjacent (Def. 1.4). -/
def strongProd (n m p : ℕ) : SimpleGraph (Fin n × Fin m × Fin p) :=
  SimpleGraph.fromRel fun v w => AdjOrEq (pathG n) v.1 w.1 ∧
    AdjOrEq (cycleG m) v.2.1 w.2.1 ∧ AdjOrEq (completeG p) v.2.2 w.2.2

/-- `DecidableRel` instance for the definitions, given explicitly so
that `flowNumber` typechecks at product reference points (the instance
search does not penetrate the nested `AdjOrEq` unfolding on its own). -/
instance decidableRelPathG (n : ℕ) : DecidableRel (pathG n).Adj := by
  classical
  intro u v
  exact inferInstanceAs (Decidable (u ≠ v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))
instance decidableRelCycleG (m : ℕ) : DecidableRel (cycleG m).Adj := by
  classical
  intro u v
  exact inferInstanceAs (Decidable (u ≠ v ∧ ((u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m)) ∨
    (v.val + 1 = u.val ∨ u.val + 1 = v.val ∨
    (v.val = 0 ∧ u.val + 1 = m) ∨ (u.val = 0 ∧ v.val + 1 = m)))))
instance decidableRelCompleteG (p : ℕ) : DecidableRel (completeG p).Adj := by
  classical
  intro u v
  exact inferInstanceAs (Decidable (u ≠ v ∧ (True ∨ True)))
instance decidableRelAdjOrEq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (AdjOrEq G u v) :=
  inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
instance decidableRelCatProd (n m p : ℕ) : DecidableRel (catProd n m p).Adj := by
  classical
  intro v w
  exact inferInstanceAs (Decidable (v ≠ w ∧
    (((pathG n).Adj v.1 w.1 ∧ (cycleG m).Adj v.2.1 w.2.1 ∧ (completeG p).Adj v.2.2 w.2.2) ∨
     ((pathG n).Adj w.1 v.1 ∧ (cycleG m).Adj w.2.1 v.2.1 ∧ (completeG p).Adj w.2.2 v.2.2))))
instance decidableRelStrongProd (n m p : ℕ) : DecidableRel (strongProd n m p).Adj := by
  classical
  intro v w
  exact inferInstanceAs (Decidable (v ≠ w ∧
    ((AdjOrEq (pathG n) v.1 w.1 ∧ AdjOrEq (cycleG m) v.2.1 w.2.1 ∧
      AdjOrEq (completeG p) v.2.2 w.2.2) ∨
     (AdjOrEq (pathG n) w.1 v.1 ∧ AdjOrEq (cycleG m) w.2.1 v.2.1 ∧
      AdjOrEq (completeG p) w.2.2 v.2.2))))

/-- `IsZeroSumFlow G k f`: every edge of `G` carries a nonzero integer of
absolute value `< k`, and the values at every vertex sum to zero (Def. 1.1).
Values at non-edges are unconstrained. -/
def IsZeroSumFlow {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (f : Sym2 V → ℤ) : Prop :=
  (∀ v w : V, G.Adj v w → f s(v, w) ≠ 0 ∧ |f s(v, w)| < (k : ℤ)) ∧
    ∀ v, ∑ u ∈ Finset.univ.filter (G.Adj v), f s(v, u) = 0

/-- `flowNumber G`: the least `k` admitting a zero-sum `k`-flow, or `⊤` if
none exists (Def. 1.2). -/
noncomputable def flowNumber {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ k : ℕ, x = k ∧ ∃ f : Sym2 V → ℤ, IsZeroSumFlow G k f}

/-- Adjacency in `pathG`, unfolded once (`fromRel_adj`). -/
theorem pathG_adj {n : ℕ} {u v : Fin n} :
    (pathG n).Adj u v ↔ u ≠ v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
  rw [pathG, SimpleGraph.fromRel_adj]

/-- Adjacency in `cycleG`, unfolded once (`fromRel_adj`). -/
theorem cycleG_adj {m : ℕ} {u v : Fin m} :
    (cycleG m).Adj u v ↔ u ≠ v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m)) := by
  rw [cycleG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, by tauto⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, by tauto⟩

/-- Adjacency in `completeG` is inequality. -/
theorem completeG_adj {p : ℕ} {u v : Fin p} :
    (completeG p).Adj u v ↔ u ≠ v := by
  rw [completeG, SimpleGraph.fromRel_adj]
  simp

/-- Adjacency in `catProd`: distinct vertices with all three coordinates
adjacent in their factors. -/
theorem catProd_adj {n m p : ℕ} {v w : Fin n × Fin m × Fin p} :
    (catProd n m p).Adj v w ↔ v ≠ w ∧ (pathG n).Adj v.1 w.1 ∧
      (cycleG m).Adj v.2.1 w.2.1 ∧ (completeG p).Adj v.2.2 w.2.2 := by
  rw [catProd, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.1, h.2.1, h.2.2⟩
    · exact ⟨hne, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · rintro ⟨hne, h1, h2, h3⟩
    exact ⟨hne, Or.inl ⟨h1, h2, h3⟩⟩

/-- Adjacency in `strongProd`: distinct vertices with every coordinate
equal-or-adjacent. -/
theorem strongProd_adj {n m p : ℕ} {v w : Fin n × Fin m × Fin p} :
    (strongProd n m p).Adj v w ↔ v ≠ w ∧ AdjOrEq (pathG n) v.1 w.1 ∧
      AdjOrEq (cycleG m) v.2.1 w.2.1 ∧ AdjOrEq (completeG p) v.2.2 w.2.2 := by
  rw [strongProd, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.1, h.2.1, h.2.2⟩
    · refine ⟨hne, ?_, ?_, ?_⟩
      · exact h.1.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)
      · exact h.2.1.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)
      · exact h.2.2.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)
  · rintro ⟨hne, h1, h2, h3⟩
    exact ⟨hne, Or.inl ⟨h1, h2, h3⟩⟩

end ZSFlow
