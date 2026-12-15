import Proofs.Leaper_Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.Chain
import Mathlib.Tactic.IntervalCases

/-!
# List construction of Hamiltonian cycles

One reusable builder. Given a list `L : List (Fin n)` listing
every vertex exactly once (`L.Nodup`, `L.length = n`), with consecutive vertices
adjacent (`List.IsChain G.Adj L`) and the last vertex adjacent to the head, the walk
`Walk.ofSupport` closed by the final edge is a Hamiltonian cycle. The edge finset of
the resulting walk is returned as `cycleEdges L`, and the tour predicate for it is
proved once here (`isTour_of_listCycle`); downstream modules only supply the list
and the three side conditions, plus a distinguishing edge to separate two tours.

The list order is the tour order itself: for the row `a = 1` threshold tours the lists
are the explicit vertex orders of the row `a = 1` analysis, and for family
(c) the orders `T_turn` / `T_straight` are built from staircase segments.
Segment gluing uses `List.IsChain` append lemmas, so
adjacency is only ever checked at segment junctions.
-/

namespace Leaper

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The walk obtained by closing the list `L` (head … last) with the edge last–head.
Requires the list to be nonempty; the head is the start vertex. -/
noncomputable def listCycleWalk (L : List (Fin n)) (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    G.Walk (L.head hne) (L.head hne) :=
  (Walk.ofSupport L hne hchain).append (Walk.cons hclose Walk.nil)

/-- The edge finset of the closed list walk. -/
noncomputable def cycleEdges (L : List (Fin n)) (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    Finset (Sym2 (Fin n)) :=
  (listCycleWalk L hne hchain hclose).edges.toFinset

/-- Main builder lemma: a nodup list of length `n` with chain adjacency and closing
adjacency yields a tour whose edge set is `cycleEdges L`. The three hypotheses are
exactly what the explicit vertex orders provide. -/
theorem isTour_of_listCycle {L : List (Fin n)} (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne))
    (hnodup : L.Nodup) (hlen : L.length = n) (hn3 : 3 ≤ n) :
    IsTour G (cycleEdges L hne hchain hclose) := by
  refine ⟨L.head hne, listCycleWalk L hne hchain hclose, ?_, rfl⟩
  have htailnodup : (listCycleWalk L hne hchain hclose).support.tail.Nodup := by
    unfold listCycleWalk
    rw [Walk.tail_support_append, Walk.support_ofSupport]
    have hc : (Walk.cons hclose (Walk.nil : G.Walk (L.head hne) (L.head hne))).support.tail =
        [L.head hne] := rfl
    rw [hc]
    cases L with
    | nil => exact absurd rfl hne
    | cons a t =>
      simp only [List.tail_cons, List.head_cons]
      rw [List.nodup_append]
      refine ⟨hnodup.tail, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      have hnd : y ∉ t := by
        have hh := hnodup
        simp only [List.nodup_cons] at hh
        exact hy ▸ hh.1
      exact hnd (hxy ▸ hx)
  have hne_nil : (listCycleWalk L hne hchain hclose) ≠ Walk.nil := by
    intro hnil
    have hlen2 : (listCycleWalk L hne hchain hclose).length = 0 := by
      rw [hnil]; rfl
    have hlen3 : (listCycleWalk L hne hchain hclose).length = L.length := by
      unfold listCycleWalk
      rw [Walk.length_append, Walk.length_ofSupport, Walk.length_cons, Walk.length_nil]
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
      omega
    rw [hlen, hlen2] at hlen3
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    omega
  have htrail : (listCycleWalk L hne hchain hclose).IsTrail := by
    unfold listCycleWalk
    rw [Walk.isTrail_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨Walk.edges_nodup_of_support_nodup (by rw [Walk.support_ofSupport]; exact hnodup)⟩
    · exact ⟨by simp⟩
    · rw [List.disjoint_iff_ne]
      intro e he f hf hef
      subst hef
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      -- closing edge in ofSupport edges: getVert positions give two occurrences of head in support of closed walk, contradicting tail nodup via edges count? Use mk_mem_edges: ofSupport length = n-1 >= 2, positions of head only at 0.
      have hlen_of : (Walk.ofSupport L hne hchain).length = n - 1 := by
        rw [Walk.length_ofSupport, hlen]
      have hmem : s(L.getLast hne, L.head hne) ∈ (Walk.ofSupport L hne hchain).edges := he
      rw [Walk.mk_mem_edges_iff_exists] at hmem
      obtain ⟨i, hi, hie⟩ := hmem
      have hlenL : (Walk.ofSupport L hne hchain).length = L.length - 1 := Walk.length_ofSupport hne hchain
      have hget : ∀ k (hk : k < L.length), (Walk.ofSupport L hne hchain).getVert k = L[k] := by
        intro k hk
        have hk2 : k ≤ (Walk.ofSupport L hne hchain).length := by
          rw [hlenL]; omega
        rw [Walk.getVert_eq_support_getElem _ hk2]
        congr 1
        rw [Walk.support_ofSupport]
      have hiL : i < L.length := by omega
      have hi1L : i + 1 < L.length := by omega
      have hget1 : (Walk.ofSupport L hne hchain).getVert i = L[i] := hget i hiL
      have hget2 : (Walk.ofSupport L hne hchain).getVert (i + 1) = L[i + 1] := hget (i + 1) hi1L
      rw [hget1, hget2] at hie
      have hhead' : L[0]'(by omega) = L.head hne := (List.head_eq_getElem_zero hne).symm
      have hlast' : L[L.length - 1]'(by omega) = L.getLast hne := (List.getLast_eq_getElem hne).symm
      have hinj : ∀ {x y : ℕ} (hx : x < L.length) (hy : y < L.length), L[x] = L[y] → x = y := by
        intro x y hx hy hxy
        have h2 : (⟨x, hx⟩ : Fin L.length) = ⟨y, hy⟩ := by
          have hinj2 := List.nodup_iff_injective_getElem.mp hnodup
          exact hinj2 (by simpa using hxy)
        exact congrArg Fin.val h2
      rw [Sym2.eq, Sym2.rel_iff'] at hie
      have hie' : (L[i]'hiL = L.getLast hne ∧ L[i + 1]'hi1L = L.head hne) ∨
          (L[i]'hiL = L.head hne ∧ L[i + 1]'hi1L = L.getLast hne) := by
        rcases hie with h | h
        · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rcases hie' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : i = L.length - 1 := by
          apply hinj hiL (by omega)
          rw [h1, hlast']
        have e2 : i + 1 = 0 := by
          apply hinj hi1L (by omega)
          rw [h2, hhead']
        omega
      · have e1 : i = 0 := by
          apply hinj hiL (by omega)
          rw [h1, hhead']
        have e2 : i + 1 = L.length - 1 := by
          apply hinj hi1L (by omega)
          rw [h2, hlast']
        omega
  have hcyc : (listCycleWalk L hne hchain hclose).IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨htrail, hne_nil, htailnodup⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨hcyc, ?_⟩
  intro v
  have hv : v ∈ L := by
    by_contra hvnot
    have hcard : L.toFinset.card = n := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have hsub : L.toFinset ⊆ Finset.univ.erase v := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_erase]
      exact ⟨fun hxv => hvnot (hxv ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hn : 0 < n := by omega
    omega
  have hsupp : (listCycleWalk L hne hchain hclose).support = L ++ [L.head hne] := by
    unfold listCycleWalk
    rw [Walk.support_append, Walk.support_ofSupport]
    have hc2 : (Walk.cons hclose (Walk.nil : G.Walk (L.head hne) (L.head hne))).support.tail =
        [L.head hne] := rfl
    rw [hc2]
  rw [hsupp]
  exact List.mem_append_left _ hv

/-- Distinguishing-edge criterion: if `e ∈ E₁` and `e ∉ E₂` then the tours with edge
sets `E₁, E₂` are distinct. Used at every threshold (odd `b`: edge `(1, 1+b)`;
even `b`: edge `(b, 2b)`; family (c): edge `(3a+1, 4a+1)`). -/
theorem tour_ne_of_mem_notMem {E₁ E₂ : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (h₁ : e ∈ E₁) (h₂ : e ∉ E₂) : E₁ ≠ E₂ := by
  intro h; rw [h] at h₁; exact h₂ h₁

/-- Membership in the closed-walk edge set from consecutive entries: if `u, v` are
consecutive in `L` (or the closing pair), then `s(u, v) ∈ cycleEdges L`. Together
with an upper bound on which edges occur (from `degEqTwo` in `Leaper_Bridge`), this
pins down the full edge set in downstream arguments. -/
theorem mem_cycleEdges_of_chain {L : List (Fin n)} (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne))
    {u v : Fin n} (h : (u :: v :: []) <:+: L ∨ (u = L.getLast hne ∧ v = L.head hne)) :
    s(u, v) ∈ cycleEdges L hne hchain hclose := by
  unfold cycleEdges listCycleWalk
  rw [List.mem_toFinset, Walk.edges_append]
  rcases h with hinf | ⟨rfl, rfl⟩
  · apply List.mem_append_left
    -- consecutive pair in L gives a dart of ofSupport
    have hadj : G.Adj u v := Walk.adj_of_infix_support (p := Walk.ofSupport L hne hchain) (by rwa [Walk.support_ofSupport])
    have hdart : (⟨(u, v), hadj⟩ : G.Dart) ∈ (Walk.ofSupport L hne hchain).darts := by
      rw [Walk.mem_darts_iff_fst_snd_infix_support]
      rwa [Walk.support_ofSupport]
    have := Walk.edge_mem_edges_of_mem_darts hdart
    simpa using this
  · apply List.mem_append_right
    simp

/-- Edge-set upper bound from the closed walk: every edge of `cycleEdges L` is a
consecutive pair of `L` or the closing pair, in one order or the other. -/
theorem cycleEdges_subset {L : List (Fin n)} (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    ∀ e ∈ cycleEdges L hne hchain hclose,
      ∃ u v : Fin n, e = s(u, v) ∧
        ((u :: v :: []) <:+: L ∨ (v :: u :: []) <:+: L ∨
         (u = L.getLast hne ∧ v = L.head hne) ∨ (v = L.getLast hne ∧ u = L.head hne)) := by
  intro e he
  unfold cycleEdges listCycleWalk at he
  rw [List.mem_toFinset, Walk.edges_append, List.mem_append] at he
  rcases he with he | he
  · -- edge of ofSupport: getVert consecutive pair = infix pair in L (support = L)
    obtain ⟨i, hi, hie⟩ : ∃ i < (Walk.ofSupport L hne hchain).length,
        s((Walk.ofSupport L hne hchain).getVert i, (Walk.ofSupport L hne hchain).getVert (i + 1)) = e := by
      obtain ⟨a, b, rfl⟩ := Sym2.exists.mp (⟨e, rfl⟩ : ∃ x : Sym2 (Fin n), x = e)
      exact (Walk.mk_mem_edges_iff_exists (p := Walk.ofSupport L hne hchain)).mp he
    have hlenL : (Walk.ofSupport L hne hchain).length = L.length - 1 := Walk.length_ofSupport hne hchain
    have hget : ∀ k (hk : k < L.length), (Walk.ofSupport L hne hchain).getVert k = L[k] := by
      intro k hk
      have hk2 : k ≤ (Walk.ofSupport L hne hchain).length := by rw [hlenL]; omega
      rw [Walk.getVert_eq_support_getElem _ hk2]
      congr 1
      rw [Walk.support_ofSupport]
    have hiL1 : i + 1 < L.length := by omega
    have hiL : i < L.length := by omega
    refine ⟨L[i]'(by omega), L[i + 1]'hiL1, ?_, Or.inl ?_⟩
    · rw [hget i (by omega), hget (i + 1) hiL1] at hie
      exact hie.symm
    · -- infix [L[i], L[i+1]] in L
      have hmem1 : [L[i]'(by omega), L[i + 1]'hiL1] <:+: L := by
        have hsplit : L = L.take i ++ [L[i]'(by omega), L[i + 1]'hiL1] ++ L.drop (i + 2) := by
          conv_lhs => rw [← List.take_append_drop i L, ← List.take_append_drop 2 (L.drop i)]
          have htake2 : (L.drop i).take 2 = [L[i]'(by omega), L[i + 1]'hiL1] := by
            apply List.ext_getElem
            · simp [List.length_take]; omega
            · intro j hj1 hj2
              have hj : j < 2 := by
                have h2 : ([L[i]'(by omega), L[i + 1]'hiL1] : List (Fin n)).length = 2 := rfl
                omega
              interval_cases j
              · simp [List.getElem_take, List.getElem_drop]
              · simp [List.getElem_take, List.getElem_drop]
          rw [htake2]
          rw [List.append_assoc, List.drop_drop]
        have hinfix : [L[i]'(by omega), L[i + 1]'hiL1] <:+: L.take i ++ [L[i]'(by omega), L[i + 1]'hiL1] ++ L.drop (i + 2) :=
          ⟨L.take i, L.drop (i + 2), by rw [List.append_assoc]⟩
        rwa [← hsplit] at hinfix
      exact hmem1
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    refine ⟨L.getLast hne, L.head hne, he, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Non-membership criterion (the form used for distinguishing edges): if `s(u, v)`
is not a consecutive pair of `L` in either order and is not the closing pair, then
`s(u, v) ∉ cycleEdges L`. Direct corollary of `cycleEdges_subset`. -/
theorem notMem_cycleEdges {L : List (Fin n)} (hne : L ≠ [])
    (hchain : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne))
    {u v : Fin n}
    (h1 : ¬ ((u :: v :: []) <:+: L)) (h2 : ¬ ((v :: u :: []) <:+: L))
    (h3 : ¬ (u = L.getLast hne ∧ v = L.head hne))
    (h4 : ¬ (v = L.getLast hne ∧ u = L.head hne)) :
    s(u, v) ∉ cycleEdges L hne hchain hclose := by
  intro hm
  obtain ⟨x, y, hxy, hc⟩ := cycleEdges_subset hne hchain hclose s(u, v) hm
  have hxy' : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    have h2 : s(x, y) = s(u, v) := hxy.symm
    rw [Sym2.eq, Sym2.rel_iff'] at h2
    rcases h2 with h | h
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hc with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · rcases hc with h | h | h | h
    · exact h2 h
    · exact h1 h
    · exact h4 h
    · exact h3 h

/-- IsChain gluing across an append junction: chains on both pieces plus adjacency
of the junction pair give a chain on the concatenation. This is the workhorse for
assembling staircase segments (`D`, `M`, `L0` in family (c)). -/
theorem isChain_append_of_adj {l₁ l₂ : List (Fin n)} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (h₁ : l₁.IsChain G.Adj) (h₂ : l₂.IsChain G.Adj)
    (hj : G.Adj (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain G.Adj := by
  apply List.IsChain.append h₁ h₂
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hne₁] at hx
  rw [List.head?_eq_some_head hne₂] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  rw [← hx, ← hy]
  exact hj

end Leaper
