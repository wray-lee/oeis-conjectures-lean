import Proofs.Conj3W_Graph
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Leaper
open SimpleGraph Finset

theorem w3_cycle_iff {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Finset (Sym2 (Fin n))) : IsTour G E ↔
    (E ⊆ G.edgeFinset ∧ ∀ v : Fin n, (E.filter fun e => v ∈ e).card = 2) ∧
    (∀ f : Fin n → Bool, (∀ v w, s(v,w) ∈ E → f v = f w) → ∀ v w, f v = f w) := by
  classical
  constructor
  · intro h
    refine ⟨⟨tour_subset_edgeFinset h, degEqTwo_of_tour h⟩, ?_⟩
    intro f hf v w
    by_contra hne
    apply not_closed_of_tour h (S := univ.filter fun x => f x = f w)
      ⟨w, by simp⟩ ⟨v, by simp [hne]⟩
    intro x hx y he
    exact mem_filter.mpr ⟨mem_univ _, (hf x y he).symm.trans (mem_filter.mp hx).2⟩
  rintro ⟨⟨hs, hd⟩, hm⟩
  let H := fromEdgeSet (E : Set (Sym2 (Fin n)))
  have sub : (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet := fun _ h => mem_edgeFinset.mp (hs h)
  have le : H ≤ G := by
    unfold H
    rw [fromEdgeSet_le]
    exact fun _ h => sub h.1
  have es : H.edgeSet = ↑E := by
    rw [edgeSet_eq_iff]
    exact ⟨rfl, Set.disjoint_left.mpr fun _ he => G.edgeSet_subset_compl_diagSet (sub he)⟩
  have two (v : Fin n) : (H.neighborSet v).ncard = 2 := by
    have inc : H.incidenceSet v = ↑(E.filter fun e => v ∈ e) := by
      ext e
      change (e ∈ H.edgeSet ∧ v ∈ e) ↔ e ∈ E.filter _
      rw [es, mem_filter]; rfl
    rw [ncard_neighborSet, ← ncard_incidenceSet, inc, Set.ncard_coe_finset, hd]
  have cyc : H.IsCycles := fun v _ => two v
  let a : Fin n := ⟨0, by omega⟩
  let c := H.connectedComponentMk a
  have ha : a ∈ c.supp := rfl
  have hnbr : (H.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [two]; decide)
  obtain ⟨p, hp, hv⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hnbr
  have allv (v : Fin n) : v ∈ p.support := by
    rw [← Walk.mem_verts_toSubgraph, hv]
    have h := hm (fun x => decide (x ∈ c.supp)) (by
      intro x y he
      have adj : H.Adj x y := by
        change s(x,y) ∈ H.edgeSet
        rw [es]; exact he
      simp only [c.mem_supp_congr_adj adj]) v a
    exact of_decide_eq_true (h.trans (decide_eq_true ha))
  have ham : p.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, allv⟩
  have ht : IsTour H p.edges.toFinset := ⟨a, p, ham, rfl⟩
  have incl : p.edges.toFinset ⊆ E := by
    intro e he
    have h := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [es] at h
    exact h
  have eq : p.edges.toFinset = E := by
    apply Subset.antisymm incl
    rintro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have same : (p.edges.toFinset.filter fun e => x ∈ e) = E.filter fun e => x ∈ e :=
        eq_of_subset_of_card_le (filter_subset_filter _ incl)
          (le_of_eq ((hd x).trans (degEqTwo_of_tour ht x).symm))
      exact (mem_filter.mp (same.symm ▸ (show s(x,y) ∈ E.filter fun e => x ∈ e from
        mem_filter.mpr ⟨he, by simp⟩) : s(x,y) ∈ p.edges.toFinset.filter fun e => x ∈ e)).1
  refine ⟨a, p.mapLe le, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨(Walk.isCycle_mapLe le).mpr hp, ?_⟩, ?_⟩
  · rw [Walk.support_mapLe_eq_support]; exact allv
  · rw [Walk.edges_mapLe_eq_edges]; exact eq

variable {d r : ℕ}

theorem w3_cycle (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : w3Edges d r) : IsTour (w3Graph d r) E ↔ w3Two d r E ∧ w3Mono d r E :=
  w3_cycle_iff (n := w3N d r) (by unfold w3N; omega) (w3Graph d r) E

#print axioms w3_cycle_iff
#print axioms w3_cycle
end Leaper
