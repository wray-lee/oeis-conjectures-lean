module

public import Proofs.ZdgConj12

import PaperLib.GroupTheory.Semigroup.ZeroDivisor
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Clique-complement calculus modulo open-neighborhood equivalence

Fix an `n`-clique `a : Fin n -> V` (range a clique, `cliqueNum = n`, `3 <= n`) in the
zero-divisor graph `G = Semigroup.zeroDivisorGraph S` of a commutative semigroup with
zero `S` satisfying `G.IsUniquelyComplemented`, and orthogonal partners `b i` with
`a i ⊥ b i`.

Where the `HasUniqueComplement` version (arXiv:2604.15535, Basic.lean) proves
`N(b' i) = {c i}` (singleton), here the conclusion is the class statement
`N(b' i) = {x | N(x) = N(c i)}`: orthogonal partners are unique only up to
open-neighborhood equivalence, which is exactly the reduced-graph quotient.
Everything downstream (`uProd`, adjacency iff union = univ, orthogonality of
complementary subset products) is phrased modulo that equivalence.

Theorems take the fixed data explicitly (no section variables beyond `S`):
`hn huniq hclique a ha b hb` in this order where used. `uProd` packages subset
products; its complement is `Finset.univ \\ I` (sdiff) rather than `Iᶜ`.

Proofs adapted from arXiv:2604.15535 Basic.lean (CC BY 4.0), with the
`HasUniqueComplement` hypotheses replaced by `IsUniquelyComplemented` throughout.
-/

public section

namespace ZdgConj11

open SimpleGraph

section Products

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

private theorem exists_ne_fin {n : ℕ} (hn2 : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases hi0 : i = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hi0)
    omega
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 h.symm⟩

private theorem exists_third_fin {n : ℕ} (hn3 : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle : ({i, j} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_insert_le i {j}).trans (by simp)
    simpa only [Finset.card_fin] using lt_of_le_of_lt hle (by omega)
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private theorem adj_a_of_ne {n : ℕ} {a : Fin n ↪ Semigroup.nonZeroZeroDivisors S}
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {i j : Fin n} (hij : i ≠ j) :
    (Semigroup.zeroDivisorGraph S).Adj (a i) (a j) :=
  ha ⟨i, rfl⟩ ⟨j, rfl⟩ (a.injective.ne hij)

/-- In an `n`-clique with `n >= 3`, distinct clique vertices lie on a triangle and are
not orthogonal. -/
theorem nClique_not_isOrthogonal {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) (i j : Fin n) :
    ¬ (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (a j) := by
  intro ho
  obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
  have hcik : (Semigroup.zeroDivisorGraph S).Adj (a i) (a k) :=
    adj_a_of_ne ha (fun e ↦ hki e.symm)
  have hcjk : (Semigroup.zeroDivisorGraph S).Adj (a j) (a k) :=
    adj_a_of_ne ha (fun e ↦ hkj e.symm)
  exact ho.2 (a k) ⟨hcik, hcjk⟩

/-- For `i != j`: `b i != a j`, `a i` is not adjacent to `b j`, and
`(a i).1 * (b j).1 != 0`. -/
theorem nClique_complement_ne_and_not_adj {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {i j : Fin n} (hij : i ≠ j) :
    b i ≠ a j ∧ ¬ (Semigroup.zeroDivisorGraph S).Adj (a i) (b j) ∧
      (a i).1 * (b j).1 ≠ 0 := by
  have hne : b i ≠ a j := fun h ↦ nClique_not_isOrthogonal hn a ha i j (h ▸ hb i)
  have hnadj : ¬ (Semigroup.zeroDivisorGraph S).Adj (a i) (b j) := fun hadj ↦ by
    have hcij : (Semigroup.zeroDivisorGraph S).Adj (a i) (a j) := adj_a_of_ne ha hij
    exact (hb j).2 (a i) ⟨hcij.symm, hadj.symm⟩
  have hmul : (a i).1 * (b j).1 ≠ 0 := fun hz ↦ by
    have hne_ij : a i ≠ b j := fun h ↦ nClique_not_isOrthogonal hn a ha j i (h ▸ hb j)
    exact hnadj (Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_ij, hz⟩)
  exact ⟨hne, hnadj, hmul⟩

/-- Triangle contradiction used in `neighborSet_complement_eq_class`. -/
private theorem triangle_contradiction {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ t : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c t) (b' t))
    {i k : Fin n} (hki : k ≠ i)
    {w₁ : Semigroup.nonZeroZeroDivisors S}
    (hw1_bi : (Semigroup.zeroDivisorGraph S).Adj (b' i) w₁)
    (hw1_ck : ¬ (Semigroup.zeroDivisorGraph S).Adj w₁ (c k))
    (hw1_ne_ck : w₁ ≠ c k) :
    False := by
  obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hw1_ne_ck hw1_ck
  have hbi_z : b' i ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inl hw1_bi.symm)
  have hci_z : c i ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inr (hc ⟨k, rfl⟩ ⟨i, rfl⟩ (c.injective.ne hki)))
  have hbk_z : b' k ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inr (hb' k).adj)
  have hne_z_ci : z ≠ c i := fun h ↦ by
    rw [h, SimpleGraph.mem_closedNeighborSet] at hbk_z
    rcases hbk_z with hEq | hadj
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).1 hEq
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki.symm).2.1 hadj
  have hne_z_bi : z ≠ b' i := fun h ↦ by
    obtain ⟨j, hji, hjk⟩ := exists_third_fin hn i k
    have hcj_z : c j ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
      hz (Or.inr (hc ⟨k, rfl⟩ ⟨j, rfl⟩ (c.injective.ne hjk.symm)))
    rw [h, SimpleGraph.mem_closedNeighborSet] at hcj_z
    rcases hcj_z with hEq | hadj
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hji.symm).1 hEq.symm
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hji).2.1 hadj.symm
  rw [SimpleGraph.mem_closedNeighborSet] at hci_z hbi_z
  exact (hb' i).2 z ⟨(hci_z.resolve_left (Ne.symm hne_z_ci)).symm,
    (hbi_z.resolve_left (Ne.symm hne_z_bi)).symm⟩

/-- **Complement neighborhood = clique class**: for any `n`-clique `c` with partners
`c t ⊥ b' t`, `N(b' i)` is exactly the open-neighborhood class of `c i`.
(Needs `IsUniquelyComplemented`, not `HasUniqueComplement`.) -/
theorem neighborSet_complement_eq_class {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i))
    (i : Fin n) :
    (Semigroup.zeroDivisorGraph S).neighborSet (b' i) =
      {x : Semigroup.nonZeroZeroDivisors S |
        (Semigroup.zeroDivisorGraph S).neighborSet x =
          (Semigroup.zeroDivisorGraph S).neighborSet (c i)} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx_bi : (Semigroup.zeroDivisorGraph S).Adj (b' i) x := hx
    by_cases hx_ci : x = c i
    · subst hx_ci
      rfl
    · have hx_not_c : x ∉ Set.range c := by
        rintro ⟨k, rfl⟩
        by_cases hki : k = i
        · exact hx_ci (congrArg c hki)
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).2.1 hx_bi.symm
      by_cases htri : ∃ p : Semigroup.nonZeroZeroDivisors S,
          (Semigroup.zeroDivisorGraph S).Adj (b' i) p ∧
          (Semigroup.zeroDivisorGraph S).Adj x p
      · obtain ⟨p, hp_bi, hxp⟩ := htri
        have hpx_ne : x ≠ p := hxp.ne
        have hp_not_c : p ∉ Set.range c := by
          rintro ⟨k, rfl⟩
          by_cases hki : k = i
          · rw [hki] at hxp
            exact (hb' i).2 x ⟨hxp.symm, hx_bi⟩
          · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).2.1 hp_bi.symm
        rcases exists_erase_clique_not_adj_or hclique (by omega) c hc i hpx_ne hx_not_c
            hp_not_c hxp with ⟨k, hki, hx_nadj⟩ | ⟨k, hki, hp_nadj⟩
        · have hx_ne_ck : x ≠ c k := fun h ↦ hx_not_c ⟨k, h.symm⟩
          exact (triangle_contradiction hn c hc hb' hki hx_bi hx_nadj hx_ne_ck).elim
        · have hp_ne_ck : p ≠ c k := fun h ↦ hp_not_c ⟨k, h.symm⟩
          exact (triangle_contradiction hn c hc hb' hki hp_bi hp_nadj hp_ne_ck).elim
      · have ho : (Semigroup.zeroDivisorGraph S).IsOrthogonal (b' i) x :=
          ⟨hx_bi, fun w ⟨h₁, h₂⟩ ↦ htri ⟨w, h₁, h₂⟩⟩
        have huniq' := huniq.2 (u := b' i) (v := c i) (w := x) (hb' i).symm ho
        exact huniq'.symm
  · have hxi : (Semigroup.zeroDivisorGraph S).neighborSet x =
        (Semigroup.zeroDivisorGraph S).neighborSet (c i) := hx
    have h1 : b' i ∈ (Semigroup.zeroDivisorGraph S).neighborSet (c i) := (hb' i).adj
    have h2 : b' i ∈ (Semigroup.zeroDivisorGraph S).neighborSet x := hxi ▸ h1
    exact (show (Semigroup.zeroDivisorGraph S).Adj x (b' i) from h2).symm

/-- Absorption modulo the class: `w` in the class of `a i`, multiplied by `(b j).1`
(`j != i`), stays in the class of `a i` (returned as an existential vertex whose
underlying value is the product). -/
theorem mul_complement_same_neighborSet {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {w : Semigroup.nonZeroZeroDivisors S} {i j : Fin n}
    (hw : (Semigroup.zeroDivisorGraph S).neighborSet w =
      (Semigroup.zeroDivisorGraph S).neighborSet (a i))
    (hji : j ≠ i) :
    ∃ w' : Semigroup.nonZeroZeroDivisors S, w'.1 = w.1 * (b j).1 ∧
      (Semigroup.zeroDivisorGraph S).neighborSet w' =
        (Semigroup.zeroDivisorGraph S).neighborSet (a i) := by
  have hne : w.1 * (b j).1 ≠ 0 := by
    intro hz
    have h1 : ¬ (Semigroup.zeroDivisorGraph S).Adj w (b j) := by
      intro hadj
      have hmem : b j ∈ (Semigroup.zeroDivisorGraph S).neighborSet (a i) := by
        rw [← hw]; exact hadj
      exact (nClique_complement_ne_and_not_adj hn a ha hb hji.symm).2.1
        (show (Semigroup.zeroDivisorGraph S).Adj (a i) (b j) from hmem)
    have hne_wb : w ≠ b j := by
      intro he
      obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
      have hak : a k ∈ (Semigroup.zeroDivisorGraph S).neighborSet (a i) :=
        adj_a_of_ne ha (fun e ↦ hki e.symm)
      have hak2 : a k ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b j) := by
        rw [← he]; exact hw ▸ hak
      have h3 : (a k).1 * (b j).1 = 0 :=
        (Semigroup.zeroDivisorGraph_adj.mp hak2.symm).2
      exact (nClique_complement_ne_and_not_adj hn a ha hb hkj).2.2 h3
    exact h1 (Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_wb, hz⟩)
  have hmul0 : (w.1 * (b j).1) * (b i).1 = 0 := by
    have hbi : b i ∈ (Semigroup.zeroDivisorGraph S).neighborSet (a i) := (hb i).adj
    have hbi2 : b i ∈ (Semigroup.zeroDivisorGraph S).neighborSet w := hw.symm ▸ hbi
    have h0 : w.1 * (b i).1 = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp (show (Semigroup.zeroDivisorGraph S).Adj w (b i)
        from hbi2)).2
    rw [mul_assoc, mul_comm' (b j).1 (b i).1, ← mul_assoc, h0, zero_mul]
  set w' : Semigroup.nonZeroZeroDivisors S :=
    ⟨w.1 * (b j).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hne (b i).2.1 hmul0⟩ with hw'def
  have hw'_ne_bi : w' ≠ b i := by
    intro he
    have hval : w.1 * (b j).1 = (b i).1 := congrArg Subtype.val he
    have h0 : (b i).1 * (a j).1 = 0 := by
      rw [← hval, mul_assoc, mul_comm' (b j).1 (a j).1]
      have haj : (a j).1 * (b j).1 = 0 :=
        (Semigroup.zeroDivisorGraph_adj.mp (hb j).adj).2
      rw [haj, mul_zero]
    exact (nClique_complement_ne_and_not_adj hn a ha hb hji).2.2
      (by rw [mul_comm' (a j).1 (b i).1]; exact h0)
  have hadj : (Semigroup.zeroDivisorGraph S).Adj (b i) w' :=
    Semigroup.zeroDivisorGraph_adj.mpr ⟨hw'_ne_bi.symm, by
      show (b i).1 * w'.1 = 0
      rw [mul_comm' (b i).1 (w'.1)]; exact hmul0⟩
  have hclass := neighborSet_complement_eq_class hn huniq hclique a ha hb i
  have hmem : w' ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b i) := hadj
  rw [hclass] at hmem
  exact ⟨w', rfl, hmem⟩

/-- Finite-product absorption modulo the class: `w` in the class of `a i`, multiplied
by the `b`-product over a nonempty `I` with `i ∉ I`, stays in the class of `a i`. -/
theorem mul_finsetProd_same_neighborSet {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {w : Semigroup.nonZeroZeroDivisors S} {i : Fin n}
    (hw : (Semigroup.zeroDivisorGraph S).neighborSet w =
      (Semigroup.zeroDivisorGraph S).neighborSet (a i))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hi : i ∉ I) :
    ∃ w' : Semigroup.nonZeroZeroDivisors S,
      w'.1 = w.1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI ∧
      (Semigroup.zeroDivisorGraph S).neighborSet w' =
        (Semigroup.zeroDivisorGraph S).neighborSet (a i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction generalizing w with
  | singleton x =>
    have hx_ne : x ≠ i := fun e ↦ hi (e ▸ Finset.mem_singleton_self x)
    obtain ⟨w', hw'1, hw'2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb hw hx_ne
    refine ⟨w', ?_, hw'2⟩
    rw [hw'1, Semigroup.finsetProd_singleton]
  | cons x t hxt ht ih =>
    have hx_ne : x ≠ i := fun e ↦ hi (e ▸ Finset.mem_cons_self x t)
    have hi_t : i ∉ t := fun h ↦ hi (Finset.mem_cons_of_mem h)
    obtain ⟨w₁, hw₁1, hw₁2⟩ := ih hw hi_t
    obtain ⟨w₂, hw₂1, hw₂2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb hw₁2 hx_ne
    have hcons : Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.cons x t hxt)
        (Finset.cons_nonempty hxt) =
        (b x).1 * Semigroup.finsetProd (fun r ↦ (b r).1) t ht := by
      simpa only [Finset.cons_eq_insert] using
        Semigroup.finsetProd_insert_of_notMem (fun r ↦ (b r).1) ht hxt
    refine ⟨w₂, ?_, hw₂2⟩
    rw [hw₂1, hw₁1, hcons]
    ac_rfl

/-- Core: the square \`(b k).1 * (b k).1\` is a vertex \`b2\` orthogonal to \`a k\` with
\`N(b2) = N(b k)\`. -/
private theorem complement_sq_class {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (k : Fin n) :
    ∃ b2 : Semigroup.nonZeroZeroDivisors S, b2.1 = (b k).1 * (b k).1 ∧
      (Semigroup.zeroDivisorGraph S).IsOrthogonal (a k) b2 ∧
      (Semigroup.zeroDivisorGraph S).neighborSet b2 =
        (Semigroup.zeroDivisorGraph S).neighborSet (b k) := by
  obtain ⟨i₀, hi₀k⟩ := exists_ne_fin (by omega : 2 ≤ n) k
  have hik : i₀ ≠ k := hi₀k
  obtain ⟨w₁, hw₁1, hw₁2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
    (w := a i₀) rfl (show k ≠ i₀ from fun e ↦ hik e.symm)
  obtain ⟨w₂, hw₂1, hw₂2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
    hw₁2 (show k ≠ i₀ from fun e ↦ hik e.symm)
  have hsq_ne : (b k).1 * (b k).1 ≠ 0 := by
    intro hz
    have hv : w₂.1 = (a i₀).1 * ((b k).1 * (b k).1) := by
      rw [hw₂1, hw₁1, mul_assoc]
    rw [hz, mul_zero] at hv
    exact w₂.2.1 hv
  have hak_bk : (a k).1 * (b k).1 = 0 :=
    (Semigroup.zeroDivisorGraph_adj.mp (hb k).adj).2
  have hsq_ak : ((b k).1 * (b k).1) * (a k).1 = 0 := by
    rw [mul_assoc, mul_comm' (b k).1 (a k).1, hak_bk, mul_zero]
  set b2 : Semigroup.nonZeroZeroDivisors S :=
    ⟨(b k).1 * (b k).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hsq_ne (a k).2.1 hsq_ak⟩
    with hb2def
  have hb2_ne_ak : b2 ≠ a k := fun hEq ↦ by
    have hval : (b k).1 * (b k).1 = (a k).1 := congrArg Subtype.val hEq
    have hv : w₂.1 = (a i₀).1 * (a k).1 := by rw [hw₂1, hw₁1, mul_assoc, hval]
    have hai_ak : (a i₀).1 * (a k).1 = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp (adj_a_of_ne ha hik)).2
    rw [hai_ak] at hv
    exact w₂.2.1 hv
  have hadj_ak_b2 : (Semigroup.zeroDivisorGraph S).Adj (a k) b2 :=
    Semigroup.zeroDivisorGraph_adj.mpr ⟨hb2_ne_ak.symm, mul_comm' (a k).1 b2.1 ▸ hsq_ak⟩
  -- a k ⊥ b2: no common neighbor
  have horth : (Semigroup.zeroDivisorGraph S).IsOrthogonal (a k) b2 := by
    refine ⟨hadj_ak_b2, fun z hz ↦ ?_⟩
    obtain ⟨hz_ak, hz_b2⟩ := hz
    have hxb20 : z.1 * ((b k).1 * (b k).1) = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp hz_b2.symm).2
    by_cases hcase : z.1 * (b k).1 = 0
    · -- z adjacent to a k and b k, contradicting a k ⊥ b k (z ≠ b k since cube ≠ 0)
      have hcube_ne : (a i₀).1 * (((b k).1 * (b k).1) * (b k).1) ≠ 0 := by
        obtain ⟨w₃, hw₃1, -⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
          hw₂2 (show k ≠ i₀ from fun e ↦ hik e.symm)
        intro hzc
        have hv : w₃.1 = (a i₀).1 * (((b k).1 * (b k).1) * (b k).1) := by
          rw [hw₃1, hw₂1, hw₁1]; ac_rfl
        rw [hzc] at hv
        exact w₃.2.1 hv
      have hz_ne_bk : z ≠ b k := fun h ↦ by
        have hval : z.1 = (b k).1 := congrArg Subtype.val h
        have h0 : ((b k).1 * (b k).1) * (b k).1 = 0 := by
          have h2 : ((b k).1 * (b k).1) * (b k).1 = z.1 * ((b k).1 * (b k).1) := by
            rw [mul_assoc, hval]
          rw [h2]; exact hxb20
        have h1 : (a i₀).1 * (((b k).1 * (b k).1) * (b k).1) = 0 := by
          rw [h0, mul_zero]
        exact hcube_ne h1
      exact (hb k).2 z ⟨hz_ak, Semigroup.zeroDivisorGraph_adj.mpr
        ⟨fun e ↦ hz_ne_bk e.symm, by rw [mul_comm' (b k).1 z.1]; exact hcase⟩⟩
    · -- w = z * b k vertex in N(b k), so N(w) = N(a k); then z adjacent to all a r
      have hsq0 : (z.1 * (b k).1) * (b k).1 = 0 := by rw [mul_assoc]; exact hxb20
      set w : Semigroup.nonZeroZeroDivisors S :=
        ⟨z.1 * (b k).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hcase (b k).2.1 hsq0⟩
        with hwdef
      have hw_ne_bk : w ≠ b k := fun h ↦ by
        have hval : z.1 * (b k).1 = (b k).1 := congrArg Subtype.val h
        have h0 : (b k).1 * (b k).1 = 0 := by
          have := hxb20
          rw [← mul_assoc, hval] at this
          exact this
        exact hsq_ne h0
      have hadj_bkw : (Semigroup.zeroDivisorGraph S).Adj (b k) w :=
        Semigroup.zeroDivisorGraph_adj.mpr ⟨hw_ne_bk.symm, by
          show (b k).1 * w.1 = 0
          rw [mul_comm' (b k).1 w.1]; exact hsq0⟩
      have hclass := neighborSet_complement_eq_class hn huniq hclique a ha hb k
      have hmemw : w ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b k) := hadj_bkw
      rw [hclass] at hmemw
      have hz_all : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj z (a r) := by
        intro r
        by_cases hrk : r = k
        · exact hrk ▸ hz_ak.symm
        · obtain ⟨u_r, hu_r1, hu_r2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
            (w := a r) rfl (show k ≠ r from fun e ↦ hrk e.symm)
          have hprod0 : z.1 * u_r.1 = 0 := by
            rw [hu_r1]
            have h1 : z.1 * ((a r).1 * (b k).1) = (z.1 * (b k).1) * (a r).1 := by ac_rfl
            rw [h1]
            have har : (a r) ∈ (Semigroup.zeroDivisorGraph S).neighborSet (a k) :=
              adj_a_of_ne ha (fun e ↦ hrk e.symm)
            have har2 : (a r) ∈ (Semigroup.zeroDivisorGraph S).neighborSet w := by
              rw [hmemw]; exact har
            have h2 : w.1 * (a r).1 = 0 :=
              (Semigroup.zeroDivisorGraph_adj.mp (show (Semigroup.zeroDivisorGraph S).Adj w (a r)
                from har2)).2
            exact h2
          have hz_ne_ur : z ≠ u_r := by
            intro he
            obtain ⟨u_r2, hu_r21, hu_r22⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
              (w := u_r) hu_r2 (show k ≠ r from fun e ↦ hrk e.symm)
            have hval : u_r2.1 = w.1 := by
              rw [hu_r21, ← he]
            have hEq : u_r2 = w := Subtype.ext hval
            rw [hEq] at hu_r22
            have hcc : (Semigroup.zeroDivisorGraph S).neighborSet (a k) =
                (Semigroup.zeroDivisorGraph S).neighborSet (a r) := hmemw.symm.trans hu_r22
            exact not_adj_of_openNeighborEquiv hcc (adj_a_of_ne ha (fun e ↦ hrk e.symm))
          have hadj_zur : (Semigroup.zeroDivisorGraph S).Adj z u_r :=
            Semigroup.zeroDivisorGraph_adj.mpr ⟨hz_ne_ur, hprod0⟩
          have hmemz : z ∈ (Semigroup.zeroDivisorGraph S).neighborSet u_r :=
            (show (Semigroup.zeroDivisorGraph S).Adj u_r z from hadj_zur.symm)
          rw [hu_r2] at hmemz
          exact (show (Semigroup.zeroDivisorGraph S).Adj (a r) z from hmemz).symm
      have hz_not_a : z ∉ Set.range a := by
        rintro ⟨r, rfl⟩
        exact (hz_all r).ne rfl
      obtain ⟨r, hr⟩ := not_forall_adj_nClique (G := Semigroup.zeroDivisorGraph S) hclique
        (by omega) a ha hz_not_a
      exact hr (hz_all r)
  refine ⟨b2, rfl, horth, ?_⟩
  exact huniq.2 (u := a k) (v := b2) (w := b k) horth (hb k)

/-- **Complement square class**: `N((b k)^2) = N(b k)`. -/
theorem neighborSet_complement_sq_eq {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (k : Fin n) :
    ∃ b2 : Semigroup.nonZeroZeroDivisors S, b2.1 = (b k).1 * (b k).1 ∧
      (Semigroup.zeroDivisorGraph S).neighborSet b2 =
        (Semigroup.zeroDivisorGraph S).neighborSet (b k) := by
  obtain ⟨b2, h1, -, h3⟩ := complement_sq_class hn huniq hclique a ha hb k
  exact ⟨b2, h1, h3⟩

/-- **Full annihilation**: the product of all complements is `0`. -/
theorem finsetProd_univ_complement_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i)) :
    Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  by_contra hne0
  have hmul_a : ∀ i : Fin n,
      Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ Finset.univ_nonempty * (a i).1 = 0 :=
    fun i ↦ by
      rw [mul_comm']
      exact Semigroup.mul_finsetProd_eq_zero_of_mem Finset.univ_nonempty (Finset.mem_univ i)
        (Semigroup.zeroDivisorGraph_adj.mp (hb i).adj).2
  set p : S := Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ Finset.univ_nonempty with hpdef
  have hp0 : p ≠ 0 := hne0
  set pv : Semigroup.nonZeroZeroDivisors S :=
    ⟨p, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hp0 (a ⟨0, by omega⟩).2.1
      (hmul_a ⟨0, by omega⟩)⟩ with hpvdef
  by_cases hpa : pv ∈ Set.range a
  · obtain ⟨k, hkx⟩ := hpa
    obtain ⟨b2, hb21, hb23⟩ := neighborSet_complement_sq_eq hn huniq hclique a ha hb k
    obtain ⟨i₀, hi₀k⟩ := exists_ne_fin (by omega : 2 ≤ n) k
    have hik : i₀ ≠ k := hi₀k
    have herase_ne : (Finset.univ.erase k).Nonempty :=
      ⟨i₀, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i₀⟩⟩
    -- q := prod over (univ.erase k) of b, as a vertex in [a i₀] via w := a i₀ trick:
    -- mul_finsetProd with w := a i₀ would give (a i₀)*prod; instead use prod directly and
    -- membership from mul_finsetProd applied to a i₀ then divide? Simpler: qv.1 := prod,
    -- membership: prod ≠ 0 (from a i₀ * prod ≠ 0) and prod annihilated by (a i₀).
    have hprod_ne_a : (a k).1 * Semigroup.finsetProd (fun r ↦ (b r).1)
        (Finset.univ.erase k) herase_ne ≠ 0 := by
      have hrfl : (Semigroup.zeroDivisorGraph S).neighborSet (a k) =
          (Semigroup.zeroDivisorGraph S).neighborSet (a k) := rfl
      obtain ⟨w', hw'1, -⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
        (w := a k) hrfl herase_ne (Finset.notMem_erase k Finset.univ)
      rw [← hw'1]; exact w'.2.1
    have hprod_ne : Semigroup.finsetProd (fun r ↦ (b r).1)
        (Finset.univ.erase k) herase_ne ≠ 0 := by
      intro hz
      apply hprod_ne_a
      rw [hz, mul_zero]
    have hprod_ann : Semigroup.finsetProd (fun r ↦ (b r).1)
        (Finset.univ.erase k) herase_ne * (a i₀).1 = 0 := by
      rw [mul_comm']
      exact Semigroup.mul_finsetProd_eq_zero_of_mem herase_ne
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i₀⟩)
        (Semigroup.zeroDivisorGraph_adj.mp (hb i₀).adj).2
    set qv : Semigroup.nonZeroZeroDivisors S :=
      ⟨Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ.erase k) herase_ne,
        Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hprod_ne (a i₀).2.1 hprod_ann⟩ with hqvdef
    have hqval : qv.1 * (b k).1 = (a k).1 := by
      have herase := Semigroup.finsetProd_erase_mul (fun r ↦ (b r).1)
        (s := Finset.univ) (Finset.mem_univ k) herase_ne
      have hp_eq : p = (b k).1 * qv.1 := by
        show Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ Finset.univ_nonempty =
          (b k).1 * Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ.erase k) herase_ne
        exact herase
      rw [mul_comm' qv.1 (b k).1, ← hp_eq]
      show Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ Finset.univ_nonempty = (a k).1
      exact (congrArg Subtype.val hkx).symm
    have hq_ne_b2 : qv ≠ b2 := by
      intro he
      have hval : qv.1 = b2.1 := congrArg Subtype.val he
      have h1 : qv.1 * (a i₀).1 = 0 := hprod_ann
      have h2 : b2.1 * (a i₀).1 ≠ 0 := by
        obtain ⟨w₁, hw₁1, hw₁2⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
          (w := a i₀) rfl (show k ≠ i₀ from fun e ↦ hik e.symm)
        intro hz
        obtain ⟨w₂, hw₂1, -⟩ := mul_complement_same_neighborSet hn huniq hclique a ha hb
          hw₁2 (show k ≠ i₀ from fun e ↦ hik e.symm)
        have hv : w₂.1 = (a i₀).1 * ((b k).1 * (b k).1) := by
          rw [hw₂1, hw₁1]
          ac_rfl
        have h2 : (a i₀).1 * ((b k).1 * (b k).1) = 0 := by
          have h3 : (a i₀).1 * ((b k).1 * (b k).1) = b2.1 * (a i₀).1 := by
            rw [hb21]; ac_rfl
          rw [h3]; exact hz
        rw [h2] at hv
        exact w₂.2.1 hv
      rw [hval] at h1
      exact h2 h1
    -- q ∉ N(b k) = N(b2) since q * b k = a k ≠ 0, hence q * b2 ≠ 0
    have hq_mul_b2_ne : qv.1 * b2.1 ≠ 0 := by
      intro hz
      have hmem : qv ∈ (Semigroup.zeroDivisorGraph S).neighborSet b2 := by
        by_cases hqv_b2 : qv = b2
        · exact (hq_ne_b2 hqv_b2).elim
        · exact Semigroup.zeroDivisorGraph_adj.mpr ⟨fun e ↦ hqv_b2 e.symm, by rw [mul_comm' b2.1 qv.1]; exact hz⟩
      rw [hb23] at hmem
      have hkb : (b k).1 * qv.1 = 0 :=
        (Semigroup.zeroDivisorGraph_adj.mp hmem).2
      rw [mul_comm' (b k).1 qv.1, hqval] at hkb
      exact (a k).2.1 hkb
    -- but q * b2 = (q * b k) * b k = a k * b k = 0, contradiction
    have hq_mul_b2_zero : qv.1 * b2.1 = 0 := by
      have h1 : qv.1 * b2.1 = (qv.1 * (b k).1) * (b k).1 := by
        rw [hb21, mul_assoc]
      rw [h1, hqval]
      exact (Semigroup.zeroDivisorGraph_adj.mp (hb k).adj).2
    exact hq_mul_b2_ne hq_mul_b2_zero
  · obtain ⟨k, hk⟩ := not_forall_adj_nClique (G := Semigroup.zeroDivisorGraph S) hclique
      (by omega) a ha hpa
    have hne_pak : pv ≠ a k := fun h ↦ hpa ⟨k, h.symm⟩
    exact hk (Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_pak, hmul_a k⟩)
/-- A nonempty product of complements over `I` is `0` iff `I = univ`. -/
theorem finsetProd_complement_eq_zero_iff {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    Semigroup.finsetProd (fun r ↦ (b r).1) I hI = 0 ↔ I = Finset.univ := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨fun hz ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hnu
    have hsub : ∃ i : Fin n, i ∉ I := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨i, hi⟩ := hsub
    obtain ⟨w', hw'1, -⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
      (w := a i) rfl hI hi
    rw [hz, mul_zero] at hw'1
    exact w'.2.1 hw'1
  · subst hEq
    exact finsetProd_univ_complement_eq_zero hn huniq hclique a ha hb

/-- Every nonempty proper subset product of complements is a nonzero zero divisor:
membership in `V` (annihilated by `(a i).1` for any `i ∈ I`). -/
theorem finsetProd_complement_mem {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ) :
    Semigroup.finsetProd (fun r ↦ (b r).1) I hI ∈ Semigroup.nonZeroZeroDivisors S := by
  have hne0 : Semigroup.finsetProd (fun r ↦ (b r).1) I hI ≠ 0 :=
    mt (finsetProd_complement_eq_zero_iff hn huniq hclique a ha hb hI).mp hI_nu
  obtain ⟨i, hiI⟩ := hI
  have hmul : Semigroup.finsetProd (fun r ↦ (b r).1) I ⟨i, hiI⟩ * (a i).1 = 0 := by
    rw [mul_comm']
    exact Semigroup.mul_finsetProd_eq_zero_of_mem ⟨i, hiI⟩ hiI
      (Semigroup.zeroDivisorGraph_adj.mp (hb i).adj).2
  exact Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hne0 (a i).2.1 hmul

/-- The subset-product vertex: for `I` nonempty and `I ≠ univ`, `uProd I` is the
vertex whose underlying value is `∏_{r ∈ I} (b r).1`. -/
noncomputable def uProd {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ) :
    Semigroup.nonZeroZeroDivisors S :=
  ⟨Semigroup.finsetProd (fun r ↦ (b r).1) I hI,
    finsetProd_complement_mem hn huniq hclique a ha hb hI hI_nu⟩

/-- Value of `uProd`. -/
theorem uProd_val {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (I : Finset (Fin n)) (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ) :
    (uProd hn huniq hclique a ha hb I hI hI_nu).1 =
      Semigroup.finsetProd (fun r ↦ (b r).1) I hI := by simp only [uProd]

/-- `finsetProd` over `I ∪ J` factors through the two subset products times a
nonempty correction product, in the direction needed for `uProd_mul_eq_zero_iff`:
if `I ∪ (J \\ I)` is nonempty (always, since `I` is), then
`∏_{I∪J} = ∏_I * ∏_{J\\I}` up to proof irrelevance, and if `J \\ I` nonempty,
`∏_{J\\I} * ∏_{I∩J} = ∏_J`... (stated as a bare algebraic identity proved by
`ac_rfl`-friendly rewriting at the S level is not available; see proof). -/
private theorem finsetProd_union_eq_mul {n : ℕ}
    (f : Fin n → S) {I J : Finset (Fin n)}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hU : (I ∪ J).Nonempty)
    (hD : (J \ I).Nonempty) :
    Semigroup.finsetProd f (I ∪ J) hU = Semigroup.finsetProd f I hI *
      Semigroup.finsetProd f (J \ I) hD := by
  classical
  have hdisj : Disjoint I (J \ I) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx
  have hunion : I ∪ (J \ I) = I ∪ J := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h := Semigroup.finsetProd_union_disjoint f hI hD hdisj
  have hcong := Semigroup.finsetProd_congr hunion (hI.mono Finset.subset_union_left) hU
    (f := f) (g := f) (fun _ _ ↦ rfl)
  exact hcong.symm.trans h

/-- `uProd I * uProd J = 0` iff `I ∪ J = univ`: if the union is everything, the
full product divides it; conversely if `i ∉ I ∪ J`, absorption keeps
`(a i).1 * u_I * u_J` nonzero. -/
theorem uProd_mul_eq_zero_iff {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I J : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hJ : J.Nonempty) (hJ_nu : J ≠ Finset.univ) :
    (uProd hn huniq hclique a ha hb I hI hI_nu).1 *
      (uProd hn huniq hclique a ha hb J hJ hJ_nu).1 = 0 ↔ I ∪ J = Finset.univ := by
  classical
  rw [uProd_val, uProd_val]
  constructor
  · intro hz
    by_contra hnu
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I ∪ J := by
      by_contra hall
      push_neg at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x)
    have hiI : i ∉ I := fun h ↦ hi (Finset.mem_union_left J h)
    have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_union_right I h)
    obtain ⟨w₁, hw₁1, hw₁2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
      (w := a i) rfl hI hiI
    obtain ⟨w₂, hw₂1, -⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
      (w := w₁) hw₁2 hJ hiJ
    have hv : w₂.1 = (a i).1 * (Semigroup.finsetProd (fun r ↦ (b r).1) I hI *
        Semigroup.finsetProd (fun r ↦ (b r).1) J hJ) := by
      rw [hw₂1, hw₁1, mul_assoc]
    rw [hz, mul_zero] at hv
    exact w₂.2.1 hv
  · intro hU
    have hUnion_ne : (I ∪ J).Nonempty := hI.mono Finset.subset_union_left
    have hfull : Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne = 0 :=
      (finsetProd_complement_eq_zero_iff hn huniq hclique a ha hb hUnion_ne).mpr hU
    -- Write prod_{I ∪ J} = prod_I * prod_{J \\ I} and prod_J * prod_{I \\ J}... 
    -- Instead: prod_I * prod_J = prod_{I∪J} * prod_{I∩J} (both sides overcounts agree
    -- by disjoint-union factoring applied twice). We only need: prod_{I∪J} divides
    -- prod_I * prod_J, i.e. ∃ c, prod_I * prod_J = prod_{I∪J} * c.
    obtain ⟨c, hc⟩ : ∃ c : S, Semigroup.finsetProd (fun r ↦ (b r).1) I hI *
        Semigroup.finsetProd (fun r ↦ (b r).1) J hJ =
        Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne * c := by
      by_cases hD : (J \ I).Nonempty
      · by_cases hInter : (J ∩ I).Nonempty
        · refine ⟨Semigroup.finsetProd (fun r ↦ (b r).1) (J ∩ I) hInter, ?_⟩
          have step1 := finsetProd_union_eq_mul (fun r ↦ (b r).1) hI hJ hUnion_ne hD
          have hJeq : Semigroup.finsetProd (fun r ↦ (b r).1) J hJ =
              Semigroup.finsetProd (fun r ↦ (b r).1) (J ∩ I) hInter *
              Semigroup.finsetProd (fun r ↦ (b r).1) (J \ I) hD := by
            have hdisj : Disjoint (J ∩ I) (J \ I) := by
              rw [Finset.disjoint_left]
              intro x hx hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).2
            have hunion : (J ∩ I) ∪ (J \ I) = J := by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              tauto
            have h := Semigroup.finsetProd_union_disjoint (fun r ↦ (b r).1) hInter hD hdisj
            have hcong := Semigroup.finsetProd_congr hunion
              (hInter.mono Finset.subset_union_left) hJ
              (f := fun r ↦ (b r).1) (g := fun r ↦ (b r).1) (fun _ _ ↦ rfl)
            exact hcong.symm.trans h
          rw [hJeq]
          have hkey : ∀ x y z : S, x * (y * z) = (x * z) * y := fun x y z ↦ by ac_rfl
          rw [hkey, ← step1]
        · have hEmpty : J ∩ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hInter
          have hJIc : (I \ J) = I := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · intro hx
              exact hx.1
            · intro hxI
              refine ⟨hxI, ?_⟩
              intro hxJ
              have hmem : x ∈ J ∩ I := Finset.mem_inter.mpr ⟨hxJ, hxI⟩
              rw [hEmpty] at hmem
              exact Finset.notMem_empty x hmem
          have hI_ne2 : (I \ J).Nonempty := hJIc.symm ▸ hI
          have hJUne : (J ∪ I).Nonempty := by
            rw [Finset.union_comm]
            exact hUnion_ne
          have hsplit := finsetProd_union_eq_mul (fun r ↦ (b r).1) hJ hI hJUne hI_ne2
          have hcong := Semigroup.finsetProd_congr hJIc hI_ne2 hI
            (f := fun r ↦ (b r).1) (g := fun r ↦ (b r).1) (fun _ _ ↦ rfl)
          rw [hcong] at hsplit
          have hcongU := Semigroup.finsetProd_congr (Finset.union_comm J I) hJUne hUnion_ne
            (f := fun r ↦ (b r).1) (g := fun r ↦ (b r).1) (fun _ _ ↦ rfl)
          rw [hcongU] at hsplit
          refine ⟨Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne, ?_⟩
          calc Semigroup.finsetProd (fun r ↦ (b r).1) I hI *
                Semigroup.finsetProd (fun r ↦ (b r).1) J hJ
              = Semigroup.finsetProd (fun r ↦ (b r).1) J hJ *
                Semigroup.finsetProd (fun r ↦ (b r).1) I hI := mul_comm' _ _
            _ = Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne := hsplit.symm
            _ = Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne *
                Semigroup.finsetProd (fun r ↦ (b r).1) (I ∪ J) hUnion_ne := by
                rw [hfull, zero_mul]
      · have hEmpty : J \ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        have hJI : J ⊆ I := by
          intro x hx
          by_contra hxI
          have : x ∈ J \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
          rw [hEmpty] at this
          exact Finset.notMem_empty x this
        have hUeq : I ∪ J = I := Finset.union_eq_left.mpr hJI
        refine ⟨Semigroup.finsetProd (fun r ↦ (b r).1) J hJ, ?_⟩
        have hcong := Semigroup.finsetProd_congr hUeq hUnion_ne hI
          (f := fun r ↦ (b r).1) (g := fun r ↦ (b r).1) (fun _ _ ↦ rfl)
        rw [hcong]
    rw [hc, hfull, zero_mul]

/-- Orthogonality to the complement square: for every k, a k is orthogonal
to the vertex b2 with value (b k).1 * (b k).1. -/
theorem isOrthogonal_complement_sq {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (k : Fin n) :
    ∃ b2 : Semigroup.nonZeroZeroDivisors S, b2.1 = (b k).1 * (b k).1 ∧
      (Semigroup.zeroDivisorGraph S).IsOrthogonal (a k) b2 := by
  obtain ⟨b2, h1, h2, -⟩ := complement_sq_class hn huniq hclique a ha hb k
  exact ⟨b2, h1, h2⟩

/-- Membership of clique vertices in the neighborhood of a subset product:
a r ∈ N(uProd I) iff r ∈ I. For r ∉ I, absorption keeps (a r).1 * u_I ≠ 0.
For r ∈ I, (a r).1 * u_I = 0 and a r ≠ u_I because some s ∉ I has
(a s).1 * u_I ≠ 0 = (a s).1 * (a r).1. -/
theorem mem_neighborSet_uProd_clique_iff {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (r : Fin n) :
    a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet
        (uProd hn huniq hclique a ha hb I hI hI_nu) ↔ r ∈ I := by
  classical
  constructor
  · intro hmem
    by_contra hrI
    obtain ⟨w', hw'1, hw'2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
      (w := a r) rfl hI hrI
    have hmul0 : (a r).1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI = 0 := by
      have h2 := (Semigroup.zeroDivisorGraph_adj.mp hmem).2
      rw [uProd_val hn huniq hclique a ha hb I hI hI_nu] at h2
      rw [mul_comm']
      exact h2
    rw [← hw'1] at hmul0
    exact w'.2.1 hmul0
  · intro hrI
    obtain ⟨s, hsI⟩ : ∃ s, s ∉ I := by
      by_contra hall
      push_neg at hall
      exact hI_nu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨w', hw'1, hw'2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
      (w := a s) rfl hI hsI
    have hmul0 : (a r).1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI = 0 :=
      Semigroup.mul_finsetProd_eq_zero_of_mem hI hrI
        (Semigroup.zeroDivisorGraph_adj.mp (hb r).adj).2
    have hsr : s ≠ r := fun e ↦ hsI (e ▸ hrI)
    have hne : uProd hn huniq hclique a ha hb I hI hI_nu ≠ a r := by
      intro heq
      have hval : Semigroup.finsetProd (fun r ↦ (b r).1) I hI = (a r).1 := by
        rw [← uProd_val hn huniq hclique a ha hb I hI hI_nu]
        exact congrArg Subtype.val heq
      have h1 : (a s).1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI = 0 := by
        rw [hval]
        exact (Semigroup.zeroDivisorGraph_adj.mp (adj_a_of_ne ha hsr)).2
      rw [← hw'1] at h1
      exact w'.2.1 h1
    have hmul0' : (uProd hn huniq hclique a ha hb I hI hI_nu).1 * (a r).1 = 0 := by
      rw [uProd_val hn huniq hclique a ha hb I hI hI_nu, mul_comm']
      exact hmul0
    exact Semigroup.zeroDivisorGraph_adj.mpr ⟨hne, hmul0'⟩

/-- Two subset products have the same neighborhood iff the index sets agree. -/
theorem neighborSet_uProd_eq_iff {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I J : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hJ : J.Nonempty) (hJ_nu : J ≠ Finset.univ) :
    (Semigroup.zeroDivisorGraph S).neighborSet
        (uProd hn huniq hclique a ha hb I hI hI_nu) =
      (Semigroup.zeroDivisorGraph S).neighborSet
        (uProd hn huniq hclique a ha hb J hJ hJ_nu) ↔ I = J := by
  classical
  constructor
  · intro hEq
    ext r
    have h1 := (mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hI hI_nu r)
    have h2 := (mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hJ hJ_nu r)
    constructor
    · intro hrI
      rw [hEq] at h1
      exact h2.mp (h1.mpr hrI)
    · intro hrJ
      have hmem : a r ∈ (Semigroup.zeroDivisorGraph S).neighborSet
          (uProd hn huniq hclique a ha hb I hI hI_nu) := by
        rw [hEq]
        exact h2.mpr hrJ
      exact h1.mp hmem
  · intro hIJ
    subst hIJ
    rfl

/-- Adjacency of two subset products is equivalent to the union being
everything: uProd I and uProd J are adjacent iff I ∪ J = univ
(then I ≠ J since J ≠ univ, so the vertices differ). -/
theorem uProd_adj_iff {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I J : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hJ : J.Nonempty) (hJ_nu : J ≠ Finset.univ) :
    (Semigroup.zeroDivisorGraph S).Adj
        (uProd hn huniq hclique a ha hb I hI hI_nu)
        (uProd hn huniq hclique a ha hb J hJ hJ_nu) ↔ I ∪ J = Finset.univ := by
  classical
  constructor
  · intro hadj
    exact (uProd_mul_eq_zero_iff hn huniq hclique a ha hb hI hI_nu hJ hJ_nu).mp
      (Semigroup.zeroDivisorGraph_adj.mp hadj).2
  · intro hU
    have hne : uProd hn huniq hclique a ha hb I hI hI_nu ≠
        uProd hn huniq hclique a ha hb J hJ hJ_nu := by
      intro heq
      have hEq : (Semigroup.zeroDivisorGraph S).neighborSet
            (uProd hn huniq hclique a ha hb I hI hI_nu) =
          (Semigroup.zeroDivisorGraph S).neighborSet
            (uProd hn huniq hclique a ha hb J hJ hJ_nu) := by rw [heq]
      have hIJ : I = J :=
        (neighborSet_uProd_eq_iff hn huniq hclique a ha hb hI hI_nu hJ hJ_nu).mp hEq
      rw [hIJ] at hU
      simp only [Finset.union_idempotent] at hU
      exact hJ_nu hU
    have hmul0 : (uProd hn huniq hclique a ha hb I hI hI_nu).1 *
        (uProd hn huniq hclique a ha hb J hJ hJ_nu).1 = 0 :=
      (uProd_mul_eq_zero_iff hn huniq hclique a ha hb hI hI_nu hJ hJ_nu).mpr hU
    exact Semigroup.zeroDivisorGraph_adj.mpr ⟨hne, hmul0⟩

/-- The product over all indices except r lies in the class of a r:
N(uProd (univ.erase r)) = N(a r), because uProd (univ.erase r) is
adjacent to b r (full product is 0, and the values differ since
(a r).1 * uProd (univ.erase r) ≠ 0) hence in N(b r) = [a r]. -/
theorem uProd_erase_same_neighborSet {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    (r : Fin n) :
    (Semigroup.zeroDivisorGraph S).neighborSet
        (uProd hn huniq hclique a ha hb (Finset.univ.erase r)
          (by
            obtain ⟨k, hk⟩ := exists_ne_fin (by omega : 2 ≤ n) r
            exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)
          (by
            intro hcontra
            have hcard : (Finset.univ.erase r).card = n - 1 := by
              simp [Finset.card_erase_of_mem]
            rw [hcontra] at hcard
            simp only [Finset.card_univ, Fintype.card_fin] at hcard
            omega)) =
      (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
  classical
  -- abbreviations for the two proofs in the statement
  have hne : (Finset.univ.erase r).Nonempty := by
    obtain ⟨k, hk⟩ := exists_ne_fin (by omega : 2 ≤ n) r
    exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  have hnu : Finset.univ.erase r ≠ Finset.univ := by
    intro hcontra
    have hmem : r ∈ Finset.univ.erase r := hcontra.symm ▸ Finset.mem_univ r
    exact (Finset.mem_erase.mp hmem).1 rfl
  set u := uProd hn huniq hclique a ha hb (Finset.univ.erase r) hne hnu with hu
  -- the statement's uProd uses inline proofs; proof irrelevance identifies them
  have hmain : (Semigroup.zeroDivisorGraph S).neighborSet u =
      (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
    have hclass : u ∈ {x | (Semigroup.zeroDivisorGraph S).neighborSet x =
        (Semigroup.zeroDivisorGraph S).neighborSet (a r)} := by
      have hmem : u ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b r) := by
        have hrI : r ∉ Finset.univ.erase r := by
          simp [Finset.mem_erase]
        obtain ⟨w', hw'1, hw'2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
          (w := a r) rfl hne hrI
        have hmul_b : u.1 * (b r).1 = 0 := by
          rw [uProd_val hn huniq hclique a ha hb (Finset.univ.erase r) hne hnu]
          have herase : Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ
              (⟨r, Finset.mem_univ r⟩ : Finset.Nonempty Finset.univ) =
              (b r).1 * Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ.erase r) hne :=
            Semigroup.finsetProd_erase_mul (fun r ↦ (b r).1) (Finset.mem_univ r) hne
          have hfull : Semigroup.finsetProd (fun r ↦ (b r).1) Finset.univ
              (⟨r, Finset.mem_univ r⟩ : Finset.Nonempty Finset.univ) = 0 :=
            finsetProd_univ_complement_eq_zero hn huniq hclique a ha hb
          rw [mul_comm', ← herase]
          exact hfull
        have hne_br : u ≠ b r := by
          intro heq
          have hval : u.1 = (b r).1 := congrArg Subtype.val heq
          have h1 : (a r).1 * u.1 = 0 := by
            rw [hval]
            exact (Semigroup.zeroDivisorGraph_adj.mp (hb r).adj).2
          rw [hu, uProd_val hn huniq hclique a ha hb (Finset.univ.erase r) hne hnu] at h1
          rw [← hw'1] at h1
          exact w'.2.1 h1
        have hmul_b' : (b r).1 * u.1 = 0 := by rw [mul_comm']; exact hmul_b
        exact Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_br.symm, hmul_b'⟩
      have hclass' : (Semigroup.zeroDivisorGraph S).neighborSet u =
          (Semigroup.zeroDivisorGraph S).neighborSet (a r) := by
        have heq := neighborSet_complement_eq_class hn huniq hclique a ha hb r
        rw [heq] at hmem
        exact hmem
      exact hclass'
    exact hclass
  exact hmain
/-- A subset product is orthogonal to its complement product: no vertex is
adjacent to both uProd I and uProd (univ \ I). For t ∈ I, absorption gives
w := (a t) * uProd(univ \ I) in the class of a t; a common neighbor d
satisfies d * w = 0 and d ≠ w (else uProd(univ \ I) ∈ N(d) = N(a t),
contradicting t ∉ univ \ I), so d ∈ N(a t) for all t ∈ I, symmetrically
for t ∉ I, contradicting not_forall_adj_nClique. -/
theorem isOrthogonal_uProd_compl {n : ℕ} (hn : 3 ≤ n)
    (huniq : (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented)
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {b : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a i) (b i))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hCne : (Finset.univ \ I).Nonempty) (hCnu : Finset.univ \ I ≠ Finset.univ) :
    (Semigroup.zeroDivisorGraph S).IsOrthogonal
        (uProd hn huniq hclique a ha hb I hI hI_nu)
        (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) := by
  classical
  have hadj : (Semigroup.zeroDivisorGraph S).Adj
      (uProd hn huniq hclique a ha hb I hI hI_nu)
      (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) := by
    rw [uProd_adj_iff hn huniq hclique a ha hb hI hI_nu hCne hCnu]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, true_and]
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · exact Or.inr hxI
  refine ⟨hadj, ?_⟩
  intro d hd
  obtain ⟨hd1, hd2⟩ := hd
  have hadj' : ∀ t : Fin n, (Semigroup.zeroDivisorGraph S).Adj d (a t) := by
    intro t
    by_cases htI : t ∈ I
    · obtain ⟨w, hw1, hw2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
        (w := a t) rfl hCne (by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact fun h ↦ h htI)
      have hdu : (Semigroup.zeroDivisorGraph S).Adj d
          (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) := hd2.symm
      have hdw0 : d.1 * w.1 = 0 := by
        rw [hw1]
        have h2 : d.1 * Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ \ I) hCne = 0 :=
          (Semigroup.zeroDivisorGraph_adj.mp hdu).2
        calc d.1 * ((a t).1 * Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ \ I) hCne)
            = (a t).1 * (d.1 * Semigroup.finsetProd (fun r ↦ (b r).1) (Finset.univ \ I) hCne) := by ac_rfl
          _ = 0 := by rw [h2, mul_zero]
      have hne_w : d ≠ w := by
        intro heq
        have hmem : uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu ∈
            (Semigroup.zeroDivisorGraph S).neighborSet d := by
          have hdu' : d.1 * (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu).1 = 0 :=
            (Semigroup.zeroDivisorGraph_adj.mp hdu).2
          exact Semigroup.zeroDivisorGraph_adj.mpr ⟨fun e ↦ hdu.ne e, hdu'⟩
        have hmem2 : uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu ∈
            (Semigroup.zeroDivisorGraph S).neighborSet (a t) := by
          have hadj_hmem : (Semigroup.zeroDivisorGraph S).Adj d
              (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) := hmem
          rw [heq] at hadj_hmem
          have hmemw : uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu ∈
              (Semigroup.zeroDivisorGraph S).neighborSet w :=
            (show (Semigroup.zeroDivisorGraph S).Adj w
              (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) from hadj_hmem)
          rw [hw2] at hmemw
          exact hmemw
        have hiff := mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hCne hCnu t
        have hmem3 : a t ∈ (Semigroup.zeroDivisorGraph S).neighborSet
            (uProd hn huniq hclique a ha hb (Finset.univ \ I) hCne hCnu) := by
          exact (show (Semigroup.zeroDivisorGraph S).Adj (a t) _ from hmem2).symm
        exact (Finset.mem_sdiff.mp (hiff.mp hmem3)).2 htI
      have hadj_dw : (Semigroup.zeroDivisorGraph S).Adj d w :=
        Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_w, hdw0⟩
      have hmem : d ∈ (Semigroup.zeroDivisorGraph S).neighborSet w := hadj_dw.symm
      rw [hw2] at hmem
      exact (show (Semigroup.zeroDivisorGraph S).Adj (a t) d from hmem).symm
    · obtain ⟨w, hw1, hw2⟩ := mul_finsetProd_same_neighborSet hn huniq hclique a ha hb
        (w := a t) rfl hI htI
      have hdu : (Semigroup.zeroDivisorGraph S).Adj d
          (uProd hn huniq hclique a ha hb I hI hI_nu) := hd1.symm
      have hdw0 : d.1 * w.1 = 0 := by
        rw [hw1]
        have h2 : d.1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI = 0 :=
          (Semigroup.zeroDivisorGraph_adj.mp hdu).2
        calc d.1 * ((a t).1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI)
            = (a t).1 * (d.1 * Semigroup.finsetProd (fun r ↦ (b r).1) I hI) := by ac_rfl
          _ = 0 := by rw [h2, mul_zero]
      have hne_w : d ≠ w := by
        intro heq
        have hmem : uProd hn huniq hclique a ha hb I hI hI_nu ∈
            (Semigroup.zeroDivisorGraph S).neighborSet d := by
          have hdu' : d.1 * (uProd hn huniq hclique a ha hb I hI hI_nu).1 = 0 :=
            (Semigroup.zeroDivisorGraph_adj.mp hdu).2
          exact Semigroup.zeroDivisorGraph_adj.mpr ⟨fun e ↦ hdu.ne e, hdu'⟩
        have hmem2 : uProd hn huniq hclique a ha hb I hI hI_nu ∈
            (Semigroup.zeroDivisorGraph S).neighborSet (a t) := by
          have hadj_hmem : (Semigroup.zeroDivisorGraph S).Adj d
              (uProd hn huniq hclique a ha hb I hI hI_nu) := hmem
          rw [heq] at hadj_hmem
          have hmemw : uProd hn huniq hclique a ha hb I hI hI_nu ∈
              (Semigroup.zeroDivisorGraph S).neighborSet w :=
            (show (Semigroup.zeroDivisorGraph S).Adj w
              (uProd hn huniq hclique a ha hb I hI hI_nu) from hadj_hmem)
          rw [hw2] at hmemw
          exact hmemw
        have hiff := mem_neighborSet_uProd_clique_iff hn huniq hclique a ha hb hI hI_nu t
        have hmem3 : a t ∈ (Semigroup.zeroDivisorGraph S).neighborSet
            (uProd hn huniq hclique a ha hb I hI hI_nu) := by
          exact (show (Semigroup.zeroDivisorGraph S).Adj (a t) _ from hmem2).symm
        exact htI (hiff.mp hmem3)
      have hadj_dw : (Semigroup.zeroDivisorGraph S).Adj d w :=
        Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_w, hdw0⟩
      have hmem : d ∈ (Semigroup.zeroDivisorGraph S).neighborSet w := hadj_dw.symm
      rw [hw2] at hmem
      exact (show (Semigroup.zeroDivisorGraph S).Adj (a t) d from hmem).symm
  have hd_not_range : d ∉ Set.range a := by
    rintro ⟨k, rfl⟩
    exact absurd (hadj' k) (by
      intro hh
      exact (Semigroup.zeroDivisorGraph S).loopless.irrefl (a k) hh)
  obtain ⟨k, hk⟩ := not_forall_adj_nClique hclique (by omega) a ha hd_not_range
  exact hk (hadj' k)
end Products

end ZdgConj11
