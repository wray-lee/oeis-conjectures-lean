module

public import Proofs.ZdgProducts

import PaperLib.GroupTheory.Semigroup.ZeroDivisor
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Surjectivity and the isomorphism with the power-set graph

Fix the data of `Proofs.ZdgProducts`: `n >= 3`, `G.cliqueNum = n`, an `n`-clique
`a` with complements `b`, and `G` uniquely complemented (Conjecture 1.2, no
finiteness on `S`). Every vertex `x` has the neighborhood of some subset
product `uProd I`, and the reduced graph (quotient by open-neighborhood
equivalence) is isomorphic to Bender et al.'s model graph on
`InfSemigroup (Set (Fin n))` (Conjecture 1.1, no finiteness on `S`).
-/

public section

namespace ZdgConj11

open SimpleGraph

section Main

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Every vertex shares its open neighborhood with a subset product:
for commutatively complemented `G` with `cliqueNum = n >= 3`, each `x` satisfies
`N(x) = N(uProd I)` for some nonempty proper `I`. -/
theorem exists_uProd_same_neighborSet {n : ℕ} (hn : 3 ≤ n)
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (x : Semigroup.nonZeroZeroDivisors S) :
    ∃ (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ),
      (Semigroup.zeroDivisorGraph S).neighborSet x =
        (Semigroup.zeroDivisorGraph S).neighborSet
          (uProd hn huniq hclique a ha hb I hI hI_nu) := by
  classical
  obtain ⟨y, hxy⟩ := hC x
  -- Case 1: x is in the class of some clique vertex.
  by_cases hcase1 : ∃ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet x =
      (Semigroup.zeroDivisorGraph S).neighborSet (a r)
  · obtain ⟨r, hr⟩ := hcase1
    refine ⟨Finset.univ.erase r, ?_, ?_, ?_⟩
    · -- nonempty: n >= 3 gives another index
      obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ r := by
        by_cases hr0 : r = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by
            have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hr0); omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by
            have hv : (0 : ℕ) = r.val := congrArg Fin.val h
            exact hr0 (Fin.ext hv.symm)⟩
      exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    · intro hcontra
      have hmem : r ∈ Finset.univ.erase r := hcontra.symm ▸ Finset.mem_univ r
      exact (Finset.mem_erase.mp hmem).1 rfl
    · -- target: N(x) = N(uProd (univ.erase r))
      rw [hr]
      -- uProd_erase_same_neighborSet has inline proofs; proof irrelevance:
      have hne : (Finset.univ.erase r).Nonempty := by
        obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ r := by
          by_cases hr0 : r = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, fun h ↦ by
              have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hr0); omega⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ by
              have hv : (0 : ℕ) = r.val := congrArg Fin.val h
              exact hr0 (Fin.ext hv.symm)⟩
        exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      have hnu : Finset.univ.erase r ≠ Finset.univ := by
        intro hcontra
        have hmem : r ∈ Finset.univ.erase r := hcontra.symm ▸ Finset.mem_univ r
        exact (Finset.mem_erase.mp hmem).1 rfl
      have hmain := uProd_erase_same_neighborSet hn huniq hclique a ha hb r
      exact hmain.symm
  · -- Case 2: the partner y is in a clique class.
    by_cases hcase2 : ∃ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet y =
        (Semigroup.zeroDivisorGraph S).neighborSet (a r)
    · obtain ⟨r, hr⟩ := hcase2
      have ho : (Semigroup.zeroDivisorGraph S).IsOrthogonal x (a r) :=
        (isOrthogonal_congr_of_openNeighborEquiv rfl hr).mp hxy
      have hNb : (Semigroup.zeroDivisorGraph S).neighborSet x =
          (Semigroup.zeroDivisorGraph S).neighborSet (b r) :=
        huniq.2 ho.symm (hb r)
      refine ⟨{r}, ⟨r, Finset.mem_singleton_self r⟩, ?_, ?_⟩
      · intro hcontra
        have hcard := congrArg Finset.card hcontra
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      · -- N(x) = N(b r) and N(uProd {r}) = N(b r) since values agree
        have hnu1 : ({r} : Finset (Fin n)) ≠ Finset.univ := by
          intro hcontra
          have hcard := congrArg Finset.card hcontra
          simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        have hval : (uProd hn huniq hclique a ha hb {r} ⟨r, Finset.mem_singleton_self r⟩ hnu1).1
            = (b r).1 := by
          rw [uProd_val hn huniq hclique a ha hb {r} ⟨r, Finset.mem_singleton_self r⟩ hnu1,
            Semigroup.finsetProd_singleton]
        have hsub : (uProd hn huniq hclique a ha hb {r} ⟨r, Finset.mem_singleton_self r⟩ hnu1)
            = b r := Subtype.ext hval
        rw [hsub]
        exact hNb
    · -- Main case: neither x nor y is in a clique class.
      have hcase1' : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet x ≠
          (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
        intro r hr; exact hcase1 ⟨r, hr⟩
      have hcase2' : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet y ≠
          (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
        intro r hr; exact hcase2 ⟨r, hr⟩
      set Ix : Finset (Fin n) := Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj x (a r)) with hIxdef
      set Iy : Finset (Fin n) := Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj y (a r)) with hIydef
      have hdisj : Disjoint Ix Iy := by
        rw [Finset.disjoint_left]
        intro r hrx hry
        simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at hrx
        simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at hry
        exact hxy.2 (a r) ⟨hrx, hry⟩
      have hcover : Ix ∪ Iy = Finset.univ := by
        apply Finset.eq_univ_iff_forall.mpr
        intro r
        by_cases hx : (Semigroup.zeroDivisorGraph S).Adj x (a r)
        · exact Finset.mem_union_left Iy (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx⟩)
        · by_contra hnotin
          simp only [Finset.mem_union, hIxdef, hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at hnotin
          push_neg at hnotin
          obtain ⟨hna, hnb⟩ := hnotin
          have hy_ne_ar : y ≠ a r := by
            intro heq
            have hclass : (Semigroup.zeroDivisorGraph S).neighborSet y =
                (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by rw [heq]
            exact hcase2' r hclass
          obtain ⟨z, hzsub⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hy_ne_ar hnb
          have hx_z : x ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
            hzsub (Set.mem_union_left _ hxy.adj.symm)
          have hbr_z : b r ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
            hzsub (Set.mem_union_right _ (hb r).adj)
          rw [SimpleGraph.mem_closedNeighborSet] at hx_z hbr_z
          have hz_ne_br : z ≠ b r := by
            intro heq
            obtain ⟨t, htr⟩ : ∃ t : Fin n, t ≠ r := by
              by_cases hr0 : r = ⟨0, by omega⟩
              · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hr0); omega⟩
              · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv : (0 : ℕ) = r.val := congrArg Fin.val h; exact hr0 (Fin.ext hv.symm)⟩
            have hat_z : a t ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
              apply hzsub
              exact Set.mem_union_right _ (show (Semigroup.zeroDivisorGraph S).Adj (a r) (a t) from ha ⟨r, rfl⟩ ⟨t, rfl⟩ (a.injective.ne htr.symm))
            rw [heq, SimpleGraph.mem_closedNeighborSet] at hat_z
            rcases hat_z with hEq | hadj
            · exact (nClique_complement_ne_and_not_adj hn a ha hb htr.symm).1 hEq.symm
            · exact (nClique_complement_ne_and_not_adj hn a ha hb htr).2.1 hadj.symm
          have hz_class : (Semigroup.zeroDivisorGraph S).neighborSet z =
              (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
            have hmem : z ∈ {v : Semigroup.nonZeroZeroDivisors S |
                (Semigroup.zeroDivisorGraph S).neighborSet v =
                  (Semigroup.zeroDivisorGraph S).neighborSet (a r)} := by
              rw [← neighborSet_complement_eq_class hn huniq hclique a ha hb r]
              rcases hbr_z with hEq | hadj
              · exact absurd hEq.symm hz_ne_br
              · exact hadj.symm
            exact hmem
          have hx_class : (Semigroup.zeroDivisorGraph S).neighborSet x =
              (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
            have hmem : x ∈ {v : Semigroup.nonZeroZeroDivisors S |
                (Semigroup.zeroDivisorGraph S).neighborSet v =
                  (Semigroup.zeroDivisorGraph S).neighborSet (a r)} := by
              rw [← hz_class]
              rcases hx_z with hEq | hadj
              · rw [hEq]; rfl
              · have hmem : x ∈ (Semigroup.zeroDivisorGraph S).neighborSet z := hadj
                rw [hz_class] at hmem
                have hadj2 : (Semigroup.zeroDivisorGraph S).Adj x (a r) :=
                  (show (Semigroup.zeroDivisorGraph S).Adj (a r) x from hmem).symm
                exact (hna hadj2).elim
            exact hmem
          exact hcase1' r hx_class

      have hIx_ne : Ix.Nonempty := by
        -- some k with Adj x (a k): else Ix empty and Iy = univ, contradicting
        -- not_forall_adj_nClique at y (y not in range a since N(y) differs from all cliques)
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hIy_univ : Iy = Finset.univ := by rw [← hcover, hne, Finset.empty_union]
        have hy_not_range : y ∉ Set.range a := by
          rintro ⟨r, hr⟩
          exact hcase2' r (by rw [hr])
        obtain ⟨k, hk⟩ := not_forall_adj_nClique hclique (by omega) a ha hy_not_range
        have hkIy : k ∈ Iy := by rw [hIy_univ]; exact Finset.mem_univ k
        simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at hkIy
        exact hk hkIy
      have hIy_ne : Iy.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hIx_univ : Ix = Finset.univ := by rw [← hcover, hne, Finset.union_empty]
        have hx_not_range : x ∉ Set.range a := by
          rintro ⟨r, hr⟩
          exact hcase1' r (by rw [hr])
        obtain ⟨k, hk⟩ := not_forall_adj_nClique hclique (by omega) a ha hx_not_range
        have hkIx : k ∈ Ix := by rw [hIx_univ]; exact Finset.mem_univ k
        simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at hkIx
        exact hk hkIx
      have hIx_nu : Ix ≠ Finset.univ := by
        intro hcontra
        have hdisj2 : Disjoint Ix Iy := hdisj
        rw [hcontra] at hdisj2
        have : Iy = ∅ := by
          rw [Finset.disjoint_iff_inter_eq_empty] at hdisj2
          have hall : ∀ r : Fin n, r ∈ Iy → False := by
            intro r hr
            have hmem : r ∈ Finset.univ ∩ Iy := Finset.mem_inter.mpr ⟨Finset.mem_univ r, hr⟩
            rw [hdisj2] at hmem
            exact Finset.notMem_empty r hmem
          exact Finset.eq_empty_iff_forall_notMem.mpr (fun r hr ↦ hall r hr)
        obtain ⟨r, hr⟩ := hIy_ne
        rw [this] at hr
        exact Finset.notMem_empty r hr
      have hIy_nu : Iy ≠ Finset.univ := by
        intro hcontra
        rw [hcontra] at hdisj
        have : Ix = ∅ := by
          rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
          have hall : ∀ r : Fin n, r ∈ Ix → False := by
            intro r hr
            have hmem : r ∈ Ix ∩ Finset.univ := Finset.mem_inter.mpr ⟨hr, Finset.mem_univ r⟩
            rw [hdisj] at hmem
            exact Finset.notMem_empty r hmem
          exact Finset.eq_empty_iff_forall_notMem.mpr (fun r hr ↦ hall r hr)
        obtain ⟨r, hr⟩ := hIx_ne
        rw [this] at hr
        exact Finset.notMem_empty r hr
      have hIy_compl : Iy = Finset.univ \ Ix := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hry
          intro hrx
          rw [Finset.disjoint_left] at hdisj
          exact hdisj hrx hry
        · intro hrx
          have hmem : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd h hrx
          · exact h
      -- Both index sets have at least two elements, via the swapped-clique
      -- class lemma: if the filter for `p` were a singleton `{j}`, swapping
      -- `a j` for `q` in `neighborSet_complement_eq_class` puts `a j` in
      -- the class of `q`, contradicting the case assumption.
      have hcov_xy : ∀ r : Fin n, ¬ (Semigroup.zeroDivisorGraph S).Adj x (a r) →
          (Semigroup.zeroDivisorGraph S).Adj y (a r) := by
        intro r hrx
        have hmem : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
        rcases Finset.mem_union.mp hmem with h | h
        · simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact absurd h hrx
        · simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
      have hcov_yx : ∀ r : Fin n, ¬ (Semigroup.zeroDivisorGraph S).Adj y (a r) →
          (Semigroup.zeroDivisorGraph S).Adj x (a r) := by
        intro r hry
        have hmem : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
        rcases Finset.mem_union.mp hmem with h | h
        · simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        · simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact absurd h hry
      have key : ∀ (p q : Semigroup.nonZeroZeroDivisors S),
          (∀ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet p ≠
            (Semigroup.zeroDivisorGraph S).neighborSet (a r)) →
          (∀ r : Fin n, (Semigroup.zeroDivisorGraph S).neighborSet q ≠
            (Semigroup.zeroDivisorGraph S).neighborSet (a r)) →
          (Semigroup.zeroDivisorGraph S).IsOrthogonal p q →
          (∀ r : Fin n, ¬ (Semigroup.zeroDivisorGraph S).Adj p (a r) →
            (Semigroup.zeroDivisorGraph S).Adj q (a r)) →
          (Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r))).Nonempty →
          2 ≤ (Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r))).card := by
        intro p q hpne hqne hpq hcov hne
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < (Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r))).card :=
          Finset.card_pos.mpr hne
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp
          (show (Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r))).card = 1 by omega)
        have hj_adj : (Semigroup.zeroDivisorGraph S).Adj p (a j) := by
          have hmem : j ∈ Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r)) := by
            rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_filter.mp hmem).2
        have hnot : ∀ r : Fin n, r ≠ j → ¬ (Semigroup.zeroDivisorGraph S).Adj p (a r) := by
          intro r hrj hadj
          have hmem : r ∈ Finset.univ.filter (fun r ↦ (Semigroup.zeroDivisorGraph S).Adj p (a r)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩
          rw [hj] at hmem
          exact hrj (Finset.mem_singleton.mp hmem)
        have hq_range : q ∉ Set.range a := by
          rintro ⟨r, hr⟩
          exact hqne r (by rw [hr])
        have hinj : Function.Injective (fun r : Fin n ↦ if r = j then q else a r) := by
          intro r s hrs
          have hrs' : (if r = j then q else a r) = (if s = j then q else a s) := hrs
          by_cases hrj : r = j <;> by_cases hsj : s = j
          · exact hrj.trans hsj.symm
          · rw [if_pos hrj, if_neg hsj] at hrs'
            exact absurd (Set.mem_range.mpr ⟨s, hrs'.symm⟩) hq_range
          · rw [if_neg hrj, if_pos hsj] at hrs'
            exact absurd (Set.mem_range.mpr ⟨r, hrs'⟩) hq_range
          · rw [if_neg hrj, if_neg hsj] at hrs'
            exact a.injective hrs'
        let c' : Fin n ↪ Semigroup.nonZeroZeroDivisors S :=
          ⟨fun r ↦ if r = j then q else a r, hinj⟩
        let b' : Fin n → Semigroup.nonZeroZeroDivisors S :=
          fun i ↦ if i = j then p else b i
        have hc'eq : ∀ r : Fin n, c' r = if r = j then q else a r := fun r ↦ rfl
        have hb'eq : ∀ i : Fin n, b' i = if i = j then p else b i := fun i ↦ rfl
        have hc' : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c') := by
          intro u hu v hv huv
          obtain ⟨r, rfl⟩ := hu
          obtain ⟨s, rfl⟩ := hv
          by_cases hrj : r = j <;> by_cases hsj : s = j
          · rw [hc'eq r, hc'eq s, if_pos hrj, if_pos hsj] at huv
            exact absurd rfl huv
          · rw [hc'eq r, hc'eq s, if_pos hrj, if_neg hsj]
            exact hcov s (hnot s hsj)
          · rw [hc'eq r, hc'eq s, if_neg hrj, if_pos hsj]
            exact (hcov r (hnot r hrj)).symm
          · rw [hc'eq r, hc'eq s, if_neg hrj, if_neg hsj]
            have hrs : r ≠ s := by
              intro h
              subst h
              exact huv rfl
            exact ha ⟨r, rfl⟩ ⟨s, rfl⟩ (a.injective.ne hrs)
        have hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c' i) (b' i) := by
          intro i
          by_cases hij : i = j
          · rw [hc'eq i, hb'eq i, if_pos hij, if_pos hij]
            exact hpq.symm
          · rw [hc'eq i, hb'eq i, if_neg hij, if_neg hij]
            exact hb i
        have hclass := neighborSet_complement_eq_class hn huniq hclique c' hc' hb' j
        have hbj : b' j = p := by rw [hb'eq j, if_pos rfl]
        have hcj : c' j = q := by rw [hc'eq j, if_pos rfl]
        rw [hbj, hcj] at hclass
        have hmem : a j ∈ (Semigroup.zeroDivisorGraph S).neighborSet p := hj_adj
        rw [hclass] at hmem
        have hEq : (Semigroup.zeroDivisorGraph S).neighborSet (a j) =
            (Semigroup.zeroDivisorGraph S).neighborSet q := hmem
        exact hqne j hEq.symm
      have hIx2 : 2 ≤ Ix.card := by
        rw [hIxdef]
        exact key x y hcase1' hcase2' hxy hcov_xy (by rw [← hIxdef]; exact hIx_ne)
      have hIy2 : 2 ≤ Iy.card := by
        rw [hIydef]
        exact key y x hcase2' hcase1' hxy.symm hcov_yx (by rw [← hIydef]; exact hIy_ne)
      set ux := uProd hn huniq hclique a ha hb Ix hIx_ne hIx_nu with huxdef
      have hCne : (Finset.univ \ Ix).Nonempty := by
        rw [← hIy_compl]; exact hIy_ne
      have hCnu : Finset.univ \ Ix ≠ Finset.univ := by
        rw [← hIy_compl]; exact hIy_nu
      set uy := uProd hn huniq hclique a ha hb (Finset.univ \ Ix) hCne hCnu with huydef
      have hmem_uy : ∀ r : Fin n, a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet uy ↔ r ∈ Iy := by
        intro r
        rw [hIy_compl]
        exact mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hCne hCnu r
      have horth : (Semigroup.zeroDivisorGraph S).IsOrthogonal ux uy :=
        isOrthogonal_uProd_compl hn huniq hclique a ha hb hIx_ne hIx_nu hCne hCnu
      by_contra hne
      have hxuy_ne : (Semigroup.zeroDivisorGraph S).neighborSet x ≠
          (Semigroup.zeroDivisorGraph S).neighborSet ux := by
        intro heq
        exact hne ⟨Ix, hIx_ne, hIx_nu, heq⟩
      have hyuy_ne : (Semigroup.zeroDivisorGraph S).neighborSet y ≠
          (Semigroup.zeroDivisorGraph S).neighborSet uy := by
        intro heq
        apply hxuy_ne
        have h1 : (Semigroup.zeroDivisorGraph S).IsOrthogonal uy x :=
          (isOrthogonal_congr_of_openNeighborEquiv heq.symm rfl).mpr hxy.symm
        exact huniq.2 h1 horth.symm
      have hadj_x_uy : (Semigroup.zeroDivisorGraph S).Adj x uy := by
        by_contra hnadj
        have hx_ne_uy : x ≠ uy := by
          intro heq
          obtain ⟨r, hrIx⟩ := hIx_ne
          have hadj_r : (Semigroup.zeroDivisorGraph S).Adj x (a r) := by
            have h := hrIx
            simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h
          have hrIy : r ∉ Iy := Finset.disjoint_left.mp hdisj hrIx
          have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet uy := by
            rw [← heq]
            exact hadj_r
          exact hrIy ((hmem_uy r).mp hmem)
        obtain ⟨z, hzsub⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hx_ne_uy hnadj
        have hz_not_range : z ∉ Set.range a := by
          rintro ⟨r, hr⟩
          rw [← hr] at hzsub
          by_cases hrIx : r ∈ Ix
          · have hymem : y ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
              hzsub (Set.mem_union_left _ hxy.adj)
            rw [SimpleGraph.mem_closedNeighborSet] at hymem
            rcases hymem with heq | hadj
            · exact hcase2' r (by rw [heq])
            · have hry : r ∈ Iy := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj.symm⟩
              exact Finset.disjoint_left.mp hdisj hrIx hry
          · have hrIy : r ∈ Iy := by
              have hmem : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
              rcases Finset.mem_union.mp hmem with h | h
              · exact absurd h hrIx
              · exact h
            have humem : ux ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
              hzsub (Set.mem_union_right _ horth.adj.symm)
            rw [SimpleGraph.mem_closedNeighborSet] at humem
            rcases humem with heq | hadj
            · have hcard_erase : (Iy.erase r).card = Iy.card - 1 := Finset.card_erase_of_mem hrIy
              have hpos : 0 < (Iy.erase r).card := by omega
              obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
              have hsrhs := Finset.mem_erase.mp hs
              have hsIy : s ∈ Iy := hsrhs.2
              have hsr : s ≠ r := hsrhs.1
              have hsIx : s ∉ Ix := Finset.disjoint_right.mp hdisj hsIy
              have hmem : a s ∈ (Semigroup.zeroDivisorGraph S).neighborSet ux := by
                rw [heq]
                exact ha ⟨r, rfl⟩ ⟨s, rfl⟩ (a.injective.ne (fun h ↦ hsr h.symm))
              exact hsIx ((mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hIx_ne hIx_nu s).mp hmem)
            · have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet ux := hadj.symm
              exact hrIx ((mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hIx_ne hIx_nu r).mp hmem)
        have hall_adj : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj z (a r) := by
          intro r
          have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
            by_cases hrIx : r ∈ Ix
            · have hadj : (Semigroup.zeroDivisorGraph S).Adj x (a r) := by
                have h := hrIx
                simp only [hIxdef, Finset.mem_filter, Finset.mem_univ, true_and] at h
                exact h
              exact hzsub (Set.mem_union_left _ hadj)
            · have hrIy : r ∈ Iy := by
                have hmem2 : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
                rcases Finset.mem_union.mp hmem2 with h | h
                · exact absurd h hrIx
                · exact h
              exact hzsub (Set.mem_union_right _ ((hmem_uy r).mpr hrIy))
          rw [SimpleGraph.mem_closedNeighborSet] at hmem
          rcases hmem with heq | hadj
          · exact absurd ⟨r, heq⟩ hz_not_range
          · exact hadj
        obtain ⟨k, hk⟩ := not_forall_adj_nClique hclique (by omega) a ha hz_not_range
        exact hk (hall_adj k)
      have hadj_y_ux : (Semigroup.zeroDivisorGraph S).Adj y ux := by
        by_contra hnadj
        have hy_ne_ux : y ≠ ux := by
          intro heq
          obtain ⟨r, hrIy⟩ := hIy_ne
          have hadj_r : (Semigroup.zeroDivisorGraph S).Adj y (a r) := by
            have h := hrIy
            simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h
          have hrIx : r ∉ Ix := Finset.disjoint_right.mp hdisj hrIy
          have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet ux := by
            rw [← heq]
            exact hadj_r
          exact hrIx ((mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hIx_ne hIx_nu r).mp hmem)
        obtain ⟨z, hzsub⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hy_ne_ux hnadj
        have hz_not_range : z ∉ Set.range a := by
          rintro ⟨r, hr⟩
          rw [← hr] at hzsub
          by_cases hrIy : r ∈ Iy
          · have hxmem : x ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
              hzsub (Set.mem_union_left _ hxy.adj.symm)
            rw [SimpleGraph.mem_closedNeighborSet] at hxmem
            rcases hxmem with heq | hadj
            · exact hcase1' r (by rw [heq])
            · have hrx : r ∈ Ix := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj.symm⟩
              exact Finset.disjoint_left.mp hdisj hrx hrIy
          · have hrIx : r ∈ Ix := by
              have hmem : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
              rcases Finset.mem_union.mp hmem with h | h
              · exact h
              · exact absurd h hrIy
            have huymem : uy ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
              hzsub (Set.mem_union_right _ horth.adj)
            rw [SimpleGraph.mem_closedNeighborSet] at huymem
            rcases huymem with heq | hadj
            · have hcard_erase : (Ix.erase r).card = Ix.card - 1 := Finset.card_erase_of_mem hrIx
              have hpos : 0 < (Ix.erase r).card := by omega
              obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
              have hsrhs := Finset.mem_erase.mp hs
              have hsIx : s ∈ Ix := hsrhs.2
              have hsr : s ≠ r := hsrhs.1
              have hsIy : s ∉ Iy := Finset.disjoint_left.mp hdisj hsIx
              have hmem : a s ∈ (Semigroup.zeroDivisorGraph S).neighborSet uy := by
                rw [heq]
                exact ha ⟨r, rfl⟩ ⟨s, rfl⟩ (a.injective.ne (fun h ↦ hsr h.symm))
              exact hsIy ((hmem_uy s).mp hmem)
            · have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet uy := hadj.symm
              exact hrIy ((hmem_uy r).mp hmem)
        have hall_adj : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj z (a r) := by
          intro r
          have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
            by_cases hrIy : r ∈ Iy
            · have hadj : (Semigroup.zeroDivisorGraph S).Adj y (a r) := by
                have h := hrIy
                simp only [hIydef, Finset.mem_filter, Finset.mem_univ, true_and] at h
                exact h
              exact hzsub (Set.mem_union_left _ hadj)
            · have hrIx : r ∈ Ix := by
                have hmem2 : r ∈ Ix ∪ Iy := by rw [hcover]; exact Finset.mem_univ r
                rcases Finset.mem_union.mp hmem2 with h | h
                · exact h
                · exact absurd h hrIy
              have hmem3 : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet ux :=
                (mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hIx_ne hIx_nu r).mpr hrIx
              exact hzsub (Set.mem_union_right _ hmem3)
          rw [SimpleGraph.mem_closedNeighborSet] at hmem
          rcases hmem with heq | hadj
          · exact absurd ⟨r, heq⟩ hz_not_range
          · exact hadj
        obtain ⟨k, hk⟩ := not_forall_adj_nClique hclique (by omega) a ha hz_not_range
        exact hk (hall_adj k)
      obtain ⟨s, hsx, hsu⟩ : ∃ s : Semigroup.nonZeroZeroDivisors S,
          (Semigroup.zeroDivisorGraph S).Adj x s ∧ (Semigroup.zeroDivisorGraph S).Adj uy s := by
        by_contra hcon
        push_neg at hcon
        have horth_x_uy : (Semigroup.zeroDivisorGraph S).IsOrthogonal x uy :=
          ⟨hadj_x_uy, fun w hw ↦ hcon w hw.1 hw.2⟩
        have h1eq : (Semigroup.zeroDivisorGraph S).neighborSet uy =
            (Semigroup.zeroDivisorGraph S).neighborSet y := huniq.2 horth_x_uy hxy
        exact hyuy_ne h1eq.symm
      obtain ⟨t, hty, htu⟩ : ∃ t : Semigroup.nonZeroZeroDivisors S,
          (Semigroup.zeroDivisorGraph S).Adj y t ∧ (Semigroup.zeroDivisorGraph S).Adj ux t := by
        by_contra hcon
        push_neg at hcon
        have horth_y_ux : (Semigroup.zeroDivisorGraph S).IsOrthogonal y ux :=
          ⟨hadj_y_ux, fun w hw ↦ hcon w hw.1 hw.2⟩
        have h1eq : (Semigroup.zeroDivisorGraph S).neighborSet ux =
            (Semigroup.zeroDivisorGraph S).neighborSet x := huniq.2 horth_y_ux hxy.symm
        exact hxuy_ne h1eq.symm
      have hxt_ne : x ≠ t := by
        intro heq
        apply horth.2 x
        rw [← heq] at htu
        exact ⟨htu, hadj_x_uy.symm⟩
      have hnadj_xt : ¬ (Semigroup.zeroDivisorGraph S).Adj x t := by
        intro hadj
        apply hxy.2 t
        exact ⟨hadj, hty⟩
      obtain ⟨z, hzsub⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hxt_ne hnadj_xt
      have hs_z : s ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hzsub (Set.mem_union_left _ hsx)
      have hy_z : y ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hzsub (Set.mem_union_left _ hxy.adj)
      have huy_z : uy ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hzsub (Set.mem_union_left _ hadj_x_uy)
      have hux_z : ux ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hzsub (Set.mem_union_right _ htu.symm)
      rw [SimpleGraph.mem_closedNeighborSet] at hs_z hy_z huy_z hux_z
      rcases hs_z with hs_eq | hs_adj <;> rcases hy_z with hy_eq | hy_adj <;>
        rcases huy_z with huy_eq | huy_adj <;> rcases hux_z with hux_eq | hux_adj
      · exact hyuy_ne (by rw [hy_eq, huy_eq])
      · exact hyuy_ne (by rw [hy_eq, huy_eq])
      · rw [hy_eq, hux_eq] at hadj_y_ux
        exact (Semigroup.zeroDivisorGraph S).loopless.irrefl _ hadj_y_ux
      · exact horth.2 z ⟨hux_adj.symm, huy_adj.symm⟩
      · have h := horth.adj
        rw [hux_eq, huy_eq] at h
        exact (Semigroup.zeroDivisorGraph S).loopless.irrefl _ h
      · rw [huy_eq, hs_eq] at hsu
        exact (Semigroup.zeroDivisorGraph S).loopless.irrefl _ hsu
      · rw [hs_eq] at hsx
        exact hxy.2 z ⟨hsx, hy_adj.symm⟩
      · exact horth.2 z ⟨hux_adj.symm, huy_adj.symm⟩
      · exact hyuy_ne (by rw [hy_eq, huy_eq])
      · exact hyuy_ne (by rw [hy_eq, huy_eq])
      · rw [hy_eq, hux_eq] at hadj_y_ux
        exact (Semigroup.zeroDivisorGraph S).loopless.irrefl _ hadj_y_ux
      · exact horth.2 z ⟨hux_adj.symm, huy_adj.symm⟩
      · have h := horth.adj
        rw [hux_eq, huy_eq] at h
        exact (Semigroup.zeroDivisorGraph S).loopless.irrefl _ h
      · have hadj2 : (Semigroup.zeroDivisorGraph S).Adj y uy := by
          rw [huy_eq]; exact hy_adj.symm
        exact hxy.2 uy ⟨hadj_x_uy, hadj2⟩
      · exact horth.2 s ⟨by rw [hux_eq]; exact hs_adj, hsu⟩
      · exact horth.2 z ⟨hux_adj.symm, huy_adj.symm⟩

/-- Bender et al. 2024, Conjecture 1.1, proved without any finiteness
assumption on `S`: for a complemented zero-divisor graph with `cliqueNum = n >= 3`,
the reduced graph is isomorphic to the zero-divisor graph of the power-set
semigroup `InfSemigroup (Set (Fin n))`. The inverse map sends a power-set vertex
`A` to the class of `uProd` over the complement of `A`; adjacency matches
disjointness on the power-set side with union-equals-universe on the index
side, and surjectivity is `exists_uProd_same_neighborSet`. -/
theorem reducedGraph_iso_infSemigroup_fin {n : ℕ} (hn : 3 ≤ n)
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) :
    Nonempty ((reducedGraph (Semigroup.zeroDivisorGraph S)) ≃g (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n))))) := by
  classical
  have huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented :=
    isUniquelyComplemented_of_isComplemented hC (by omega)
  obtain ⟨a, ha⟩ := exists_nClique_zeroDivisorGraph (G := (Semigroup.zeroDivisorGraph S)) hclique
  choose b hb using fun i ↦ hC (a i)
  -- For each power-set vertex, the complementary index finset is nonempty and proper.
  have hcompl : ∀ A : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))), (Finset.univ \ A.1.val.toFinset).Nonempty ∧
      Finset.univ \ A.1.val.toFinset ≠ Finset.univ := by
    intro A
    obtain ⟨hne, hnu⟩ := Semigroup.InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp A.2
    obtain ⟨r, hr⟩ := hne
    constructor
    · -- `r` witnesses nonemptiness only if `r ∉ A`; use properness instead:
      -- `A ≠ univ` gives an element outside `A`.
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnu
      apply Set.eq_univ_of_forall
      intro t
      by_contra htA
      have hmem : t ∈ Finset.univ \ A.1.val.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by
          simp only [Set.mem_toFinset]; exact htA⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty t hmem
    · intro hcontra
      have hmem : r ∈ Finset.univ \ A.1.val.toFinset := by
        rw [hcontra]; exact Finset.mem_univ r
      have hr2 := (Finset.mem_sdiff.mp hmem).2
      simp only [Set.mem_toFinset] at hr2
      exact hr2 hr
  -- A power-set vertex from an index finset: complement, which is proper nonempty.
  have hmk : ∀ (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ),
      ∃ A : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))), A.1.val = (I : Set (Fin n))ᶜ := by
    intro I hI hI_nu
    have hne : ((I : Set (Fin n))ᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hI_nu
      apply Finset.eq_univ_of_forall
      intro t
      by_contra htI
      have hmem : t ∈ (I : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Finset.mem_coe]; exact htI
      rw [hempty] at hmem
      exact hmem
    have hnu : (I : Set (Fin n))ᶜ ≠ Set.univ := by
      obtain ⟨r, hr⟩ := hI
      intro hcontra
      have hmem : r ∈ (I : Set (Fin n))ᶜ := by rw [hcontra]; exact Set.mem_univ r
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hmem
      exact hmem hr
    exact ⟨⟨⟨(I : Set (Fin n))ᶜ⟩, Semigroup.InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr ⟨hne, hnu⟩⟩, rfl⟩
  -- Forward map: `uProd I` becomes the vertex with underlying set `Iᶜ`.
  have hval : ∀ (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ),
      ∃ A : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))), A.1.val = {x : Fin n | x ∉ I} := by
    intro I hI hI_nu
    obtain ⟨A, hA⟩ := hmk I hI hI_nu
    refine ⟨A, ?_⟩
    rw [hA]
    ext t
    simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_setOf_eq]
  -- Disjointness of the two underlying sets is union-equals-universe.
  have hunion : ∀ (I J : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
      (hJ : J.Nonempty) (hJ_nu : J ≠ Finset.univ),
      Disjoint {x : Fin n | x ∉ I} {x : Fin n | x ∉ J} ↔ I ∪ J = Finset.univ := by
    intro I J hI hI_nu hJ hJ_nu
    constructor
    · intro hdj
      apply Finset.eq_univ_of_forall
      intro t
      by_contra ht
      have hmem : ¬ (t ∉ J) := by
        intro htJ
        have hdisj := hdj
        rw [Set.disjoint_iff_inter_eq_empty] at hdisj
        have : t ∈ ({x : Fin n | x ∉ I} ∩ {x : Fin n | x ∉ J} : Set (Fin n)) :=
          ⟨fun h ↦ ht (Finset.mem_union_left J h), htJ⟩
        rw [hdisj] at this
        exact this
      have htIJ : t ∈ I ∪ J := by
        by_cases htI : t ∈ I
        · exact Finset.mem_union_left J htI
        · exact Finset.mem_union_right I (by
            by_contra htJ2
            exact hmem htJ2)
      exact ht htIJ
    · intro hU
      rw [Set.disjoint_iff_inter_eq_empty]
      apply Set.eq_empty_of_forall_notMem
      intro t htmem
      obtain ⟨htI, htJ⟩ := htmem
      have hmem : t ∈ I ∪ J := by rw [hU]; exact Finset.mem_univ t
      rcases Finset.mem_union.mp hmem with h | h
      · exact htI h
      · exact htJ h
  -- The forward direction of the isomorphism: every reduced class comes from
  -- some subset product, by surjectivity.
  have hsurj : ∀ q : Quotient (openNeighborSetoid (Semigroup.zeroDivisorGraph S)),
      ∃ (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ),
        q = ⟦uProd hn huniq hclique a ha hb I hI hI_nu⟧ := by
    intro q
    induction q using Quotient.inductionOn with | _ x =>
    obtain ⟨I, hI, hI_nu, hIeq⟩ :=
      exists_uProd_same_neighborSet hn hC huniq hclique a ha hb x
    exact ⟨I, hI, hI_nu, Quotient.sound ((openNeighborSetoid_r (Semigroup.zeroDivisorGraph S) x _).mpr hIeq)⟩
  -- Adjacency in the reduced graph between subset-product classes.
  have hadjclass : ∀ (I J : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
      (hJ : J.Nonempty) (hJ_nu : J ≠ Finset.univ),
      (reducedGraph (Semigroup.zeroDivisorGraph S)).Adj
        ⟦uProd hn huniq hclique a ha hb I hI hI_nu⟧
        ⟦uProd hn huniq hclique a ha hb J hJ hJ_nu⟧ ↔ I ∪ J = Finset.univ := by
    intro I J hI hI_nu hJ hJ_nu
    rw [reducedGraph_adj_iff]
    exact uProd_adj_iff hn huniq hclique a ha hb hI hI_nu hJ hJ_nu
  -- Assemble the isomorphism power-set side → reduced side.
  -- The forward choice function on reduced classes, via surjectivity.
  have hvalMap : ∀ q : Quotient (openNeighborSetoid (Semigroup.zeroDivisorGraph S)),
      ∃ A : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))), ∀ (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ),
        q = ⟦uProd hn huniq hclique a ha hb I hI hI_nu⟧ →
        A.1.val = {x : Fin n | x ∉ I} := by
    intro q
    obtain ⟨I, hI, hI_nu, hq⟩ := hsurj q
    obtain ⟨A, hA⟩ := hval I hI hI_nu
    refine ⟨A, ?_⟩
    intro I' hI' hI'nu hq'
    have hEq : (Semigroup.zeroDivisorGraph S).neighborSet
        (uProd hn huniq hclique a ha hb I' hI' hI'nu) =
        (Semigroup.zeroDivisorGraph S).neighborSet
          (uProd hn huniq hclique a ha hb I hI hI_nu) := by
      have h1 : ⟦uProd hn huniq hclique a ha hb I' hI' hI'nu⟧ =
          ⟦uProd hn huniq hclique a ha hb I hI hI_nu⟧ := hq'.symm.trans hq
      exact (openNeighborSetoid_r (Semigroup.zeroDivisorGraph S) _ _).mp (Quotient.exact h1)
    have hIJ : I' = I :=
      (neighborSet_uProd_eq_iff hn huniq hclique a ha hb hI' hI'nu hI hI_nu).mp hEq
    rw [hA, hIJ]
  -- Choose, for each reduced class, its power-set vertex.
  choose φ hφ using hvalMap
  -- Assemble the isomorphism reduced → power-set, then symmetrize.
  apply Nonempty.intro
  refine ({ toEquiv := ⟨φ,
      (fun A ↦ ⟦uProd hn huniq hclique a ha hb (Finset.univ \ A.1.val.toFinset)
        (hcompl A).1 (hcompl A).2⟧), ?_, ?_⟩, map_rel_iff' := ?_ } :
    (reducedGraph (Semigroup.zeroDivisorGraph S)).Iso
      (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))))
  · -- right inverse: class recovered from its power-set vertex
    intro q
    obtain ⟨I, hI, hI_nu, hq⟩ := hsurj q
    have hφq := hφ q I hI hI_nu hq
    have hIeq : Finset.univ \ (φ q).1.val.toFinset = I := by
      apply Finset.Subset.antisymm
      · intro t ht
        have ht1 := (Finset.mem_sdiff.mp ht).1
        have ht2 := (Finset.mem_sdiff.mp ht).2
        rw [hφq] at ht2
        simp only [Set.mem_toFinset, Set.mem_setOf_eq] at ht2
        by_contra htI
        exact ht2 htI
      · intro t ht
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun h ↦ ?_⟩
        have h2 : t ∈ (φ q).1.val := Set.mem_toFinset.mp h
        rw [hφq] at h2
        exact h2 ht
    rw [hq]
    have hfinset : Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ \ (φ q).1.val.toFinset) (hcompl (φ q)).1 = Semigroup.finsetProd (fun r ↦ (b r).1) I hI := Semigroup.finsetProd_congr hIeq (hcompl (φ q)).1 hI (f := fun r ↦ (b r).1) (g := fun r ↦ (b r).1) (fun _ _ ↦ rfl)
    apply Quotient.sound
    apply (openNeighborSetoid_r (Semigroup.zeroDivisorGraph S) _ _).mpr
    have hqeq : φ ⟦uProd hn huniq hclique a ha hb I hI hI_nu⟧ = φ q := by rw [hq]
    rw [hqeq]
    congr 1
    apply Subtype.ext
    rw [uProd_val hn huniq hclique a ha hb _ (hcompl (φ q)).1 (hcompl (φ q)).2, uProd_val hn huniq hclique a ha hb _ hI hI_nu, hfinset]
  · -- left inverse: power-set vertex recovered from its class
    intro A
    apply Subtype.ext
    apply Semigroup.InfSemigroup.ext
    have hφA := hφ ⟦uProd hn huniq hclique a ha hb (Finset.univ \ A.1.val.toFinset)
      (hcompl A).1 (hcompl A).2⟧ (Finset.univ \ A.1.val.toFinset) (hcompl A).1 (hcompl A).2 rfl
    rw [hφA]
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · intro ht
      have ht2 : t ∉ Finset.univ \ A.1.val.toFinset := ht
      have ht3 : t ∈ A.1.val.toFinset := by
        by_contra hnot
        exact ht2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩)
      exact Set.mem_toFinset.mp ht3
    · intro ht
      have ht2 : t ∈ A.1.val.toFinset := Set.mem_toFinset.mpr ht
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2 ht2
  · -- adjacency preservation
    intro q1 q2
    obtain ⟨I1, hI1, hI1_nu, hq1⟩ := hsurj q1
    obtain ⟨I2, hI2, hI2_nu, hq2⟩ := hsurj q2
    have hφ1 := hφ q1 I1 hI1 hI1_nu hq1
    have hφ2 := hφ q2 I2 hI2 hI2_nu hq2
    rw [hq1, hq2]
    show (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))).Adj (φ ⟦uProd hn huniq hclique a ha hb I1 hI1 hI1_nu⟧) (φ ⟦uProd hn huniq hclique a ha hb I2 hI2 hI2_nu⟧) ↔ (reducedGraph (Semigroup.zeroDivisorGraph S)).Adj ⟦uProd hn huniq hclique a ha hb I1 hI1 hI1_nu⟧ ⟦uProd hn huniq hclique a ha hb I2 hI2 hI2_nu⟧
    rw [hq1] at hφ1
    rw [hq2] at hφ2
    rw [Semigroup.InfSemigroup.zeroDivisorGraph_set_adj, hφ1, hφ2]
    rw [hunion I1 I2 hI1 hI1_nu hI2 hI2_nu, hadjclass I1 I2 hI1 hI1_nu hI2 hI2_nu]
    


/-- Bender et al. 2024, Conjecture 1.1, in cliqueNum form (no finiteness on `S`):
for a complemented zero-divisor graph with `3 <= cliqueNum`, take
`n = cliqueNum` and apply `reducedGraph_iso_infSemigroup_fin`. -/
theorem reducedGraph_iso_infSemigroup_cliqueNum
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (h3 : 3 ≤ (Semigroup.zeroDivisorGraph S).cliqueNum) :
    Nonempty ((reducedGraph (Semigroup.zeroDivisorGraph S)) ≃g
      (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup
        (Set (Fin (Semigroup.zeroDivisorGraph S).cliqueNum))))) :=
  reducedGraph_iso_infSemigroup_fin h3 hC rfl

/-- Bender et al. 2024, Conjecture 1.1, verbatim finite form: a finite complemented
zero-divisor graph with `cliqueNum = n >= 3` has reduced graph isomorphic to the
power-set model graph. This is the specialization of
`reducedGraph_iso_infSemigroup_fin`. -/
theorem reducedGraph_iso_infSemigroup_finite [Finite S] {n : ℕ} (hn : 3 ≤ n)
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) :
    Nonempty ((reducedGraph (Semigroup.zeroDivisorGraph S)) ≃g
      (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n))))) :=
  reducedGraph_iso_infSemigroup_fin hn hC hclique

/-- Bender et al. 2024, Conjecture 1.2, as the exported main theorem (no finiteness
on `S`): a complemented zero-divisor graph with `3 <= cliqueNum` is uniquely
complemented. This is `isUniquelyComplemented_of_isComplemented` from
`Proofs.ZdgConj12`. -/
theorem isUniquelyComplemented_main
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (h3 : 3 ≤ (Semigroup.zeroDivisorGraph S).cliqueNum) :
    (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented :=
  isUniquelyComplemented_of_isComplemented hC h3

end Main

end ZdgConj11
