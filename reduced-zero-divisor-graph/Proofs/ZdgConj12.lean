module

public import PaperLib.Combinatorics.SimpleGraph.Complemented
public import PaperLib.GroupTheory.Semigroup.ZeroDivisor

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Reduced graphs and Conjecture 1.2 without a finiteness assumption

Setup (Bender--Cappaert--DeCoste--DeMeyer 2024, Comm. Algebra 52(7):2852--2867):
for a commutative semigroup with zero `S`, the zero-divisor graph is
`G := Semigroup.zeroDivisorGraph S` on `V := Semigroup.nonZeroZeroDivisors S`.

This module contains:

1. The open-neighborhood setoid and the **reduced graph** `reducedGraph G`, the quotient
   of `G` by `u ~ v <-> G.neighborSet u = G.neighborSet v`, with adjacency transferred
   from representatives.
2. Clique extraction without `[Finite S]`: a `cliqueNum = n` clique gives an embedding
   `Fin n -> V` (via `SimpleGraph.exists_isNClique_cliqueNum`, which needs no finiteness,
   plus `Fintype.equivFinOfCardEq`), the maximality consequences
   `not_forall_adj_nClique` and `exists_erase_clique_not_adj_or`.
3. **Conjecture 1.2 without `[Finite S]`**: `isUniquelyComplemented_of_isComplemented`.
   The purely algebraic core lemmas `tri`, `core`, `key` below are ported verbatim
   from the open-math-agents file `proofs/arxiv-2506.16919.lean`
   (credit: @BYhwang-code), which proved Conjecture 1.2 under a `[Finite S]` assumption;
   here the finiteness is used nowhere: the triangle is extracted from
   `3 <= G.cliqueNum` directly, and orthogonality is read through the PaperLib
   `SimpleGraph.IsOrthogonal` predicate and `Semigroup.zeroDivisorGraph_adj`.
-/

public section

namespace ZdgConj11

open SimpleGraph

/-- The open-neighborhood equivalence relation: `u ~ v` iff `G.neighborSet u = G.neighborSet v`. -/
def openNeighborSetoid {V : Type*} (G : SimpleGraph V) : Setoid V where
  r u v := G.neighborSet u = G.neighborSet v
  iseqv :=
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Vertices with equal open neighborhoods are not adjacent (else `v in N(v)`). -/
theorem not_adj_of_openNeighborEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.neighborSet u = G.neighborSet v) : ¬ G.Adj u v := by
  intro hadj
  have hmem : v ∈ G.neighborSet v := by rw [← h]; exact hadj
  exact G.loopless.irrefl v hmem

/-- Adjacency is invariant under open-neighborhood equivalence on both sides. -/
theorem adj_congr_of_openNeighborEquiv {V : Type*} {G : SimpleGraph V}
    {u u' v v' : V} (hu : G.neighborSet u = G.neighborSet u')
    (hv : G.neighborSet v = G.neighborSet v') :
    (G.Adj u v ↔ G.Adj u' v') := by
  have step : ∀ {a a' b b' : V}, G.neighborSet a = G.neighborSet a' →
      G.neighborSet b = G.neighborSet b' → G.Adj a b → G.Adj a' b' := by
    intro a a' b b' ha hb hab
    have h1 : b ∈ G.neighborSet a' := by rw [← ha]; exact hab
    have h2 : a' ∈ G.neighborSet b := h1.symm
    have h3 : a' ∈ G.neighborSet b' := by rw [← hb]; exact h2
    exact (show G.Adj b' a' from h3).symm
  exact ⟨step hu hv, step hu.symm hv.symm⟩

/-- Orthogonality is invariant under open-neighborhood equivalence on both sides. -/
theorem isOrthogonal_congr_of_openNeighborEquiv {V : Type*} {G : SimpleGraph V}
    {u u' v v' : V} (hu : G.neighborSet u = G.neighborSet u')
    (hv : G.neighborSet v = G.neighborSet v') :
    (G.IsOrthogonal u v ↔ G.IsOrthogonal u' v') := by
  constructor
  · intro h
    refine ⟨(adj_congr_of_openNeighborEquiv hu hv).mp h.1, fun w hw ↦ ?_⟩
    exact h.2 w
      ⟨(adj_congr_of_openNeighborEquiv hu rfl).mpr hw.1,
       (adj_congr_of_openNeighborEquiv hv rfl).mpr hw.2⟩
  · intro h
    refine ⟨(adj_congr_of_openNeighborEquiv hu hv).mpr h.1, fun w hw ↦ ?_⟩
    exact h.2 w
      ⟨(adj_congr_of_openNeighborEquiv hu rfl).mp hw.1,
       (adj_congr_of_openNeighborEquiv hv rfl).mp hw.2⟩

/-- The reduced graph: the quotient of `G` by open-neighborhood equivalence, with
adjacency between classes detected by any representatives. -/
def reducedGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (Quotient (openNeighborSetoid G)) where
  Adj := Quotient.lift₂ (fun u v ↦ G.Adj u v)
    (fun _ _ _ _ hu hv ↦ propext (adj_congr_of_openNeighborEquiv hu hv))
  symm := by
    refine ⟨fun {x y} h ↦ ?_⟩
    induction x using Quotient.inductionOn with | _ u =>
    induction y using Quotient.inductionOn with | _ v =>
    exact (show G.Adj u v from h).symm
  loopless := by
    refine ⟨fun x h ↦ ?_⟩
    induction x using Quotient.inductionOn with | _ u =>
    exact not_adj_of_openNeighborEquiv rfl (show G.Adj u u from h)

/-- The setoid relation of `openNeighborSetoid` unfolds to equality of open
neighborhoods. (Stated here because the definition is not exposed across modules.) -/
theorem openNeighborSetoid_r {V : Type*} (G : SimpleGraph V) (u v : V) :
    (openNeighborSetoid G).r u v ↔ G.neighborSet u = G.neighborSet v :=
  Iff.rfl

/-- Adjacency in the reduced graph between classes of representatives. -/
@[simp]
theorem reducedGraph_adj_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    (reducedGraph G).Adj (Quotient.mk _ u) (Quotient.mk _ v) ↔ G.Adj u v :=
  Iff.rfl

section CliqueExtraction

variable {V : Type*} {G : SimpleGraph V}

/-- From `G.cliqueNum = n` (no finiteness on `V`), extract an `n`-clique as an embedding
`Fin n -> V` with pairwise-adjacent range. -/
theorem exists_nClique_zeroDivisorGraph {n : ℕ} (hclique : G.cliqueNum = n) :
    ∃ a : Fin n ↪ V, G.IsClique (Set.range a) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [hclique] at hs
  have hcard : Fintype.card s = n := by simpa only [Fintype.card_coe] using hs.card_eq
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have ha : G.IsClique (Set.range a) := by
    intro x hx y hy hxy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    exact hs.isClique (e i).2 (e j).2 hxy
  exact ⟨a, ha⟩

/-- A vertex outside an `n`-clique (`cliqueNum = n`) cannot be adjacent to every clique
vertex (else `insert` gives an `(n+1)`-clique, contradicting maximality). -/
theorem not_forall_adj_nClique {n : ℕ} (hclique : G.cliqueNum = n) (hn : 1 ≤ n)
    (c : Fin n ↪ V) (hc : G.IsClique (Set.range c))
    {w : V} (hw : w ∉ Set.range c) :
    ∃ k : Fin n, ¬ G.Adj w (c k) := by
  classical
  by_contra hall
  push Not at hall
  let t : Finset V := insert w (Finset.univ.image c)
  have hw_img : w ∉ Finset.univ.image c := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw ⟨k, rfl⟩
  have ht_card : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem hw_img, Finset.card_image_of_injective _ c.injective,
      Finset.card_fin]
  have ht_clique : G.IsClique (t : Set V) := by
    intro u hu v hv huv
    simp only [t, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hu hv
    rcases hu with rfl | ⟨i, rfl⟩
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact absurd rfl huv
      · exact hall j
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact (hall i).symm
      · exact hc ⟨i, rfl⟩ ⟨j, rfl⟩ huv
  have hne : G.cliqueNum ≠ 0 := by omega
  have hle := ht_clique.card_le_cliqueNum_of_ne_zero hne
  rw [ht_card, hclique] at hle
  omega

/-- If `x ≠ y` are adjacent vertices outside an `n`-clique (`cliqueNum = n`), then for the
erased index `i` and any choice of side, some other clique vertex `c k` (`k ≠ i`) fails
adjacency to `x` or to `y` (else `{x, y} ∪ (clique minus c i)` is an `(n+1)`-clique). -/
theorem exists_erase_clique_not_adj_or {n : ℕ}
    (hclique : G.cliqueNum = n) (hn : 1 ≤ n)
    (c : Fin n ↪ V) (hc : G.IsClique (Set.range c))
    (i : Fin n) {w₁ w₂ : V} (hw12 : w₁ ≠ w₂)
    (hw1 : w₁ ∉ Set.range c) (hw2 : w₂ ∉ Set.range c) (hadj : G.Adj w₁ w₂) :
    (∃ k : Fin n, k ≠ i ∧ ¬ G.Adj w₁ (c k)) ∨ (∃ k : Fin n, k ≠ i ∧ ¬ G.Adj w₂ (c k)) := by
  classical
  by_contra hnone
  push Not at hnone
  let s0 : Finset V := (Finset.univ.erase i).image c
  let t : Finset V := insert w₁ (insert w₂ s0)
  have hw1_s0 : w₁ ∉ s0 := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw1 ⟨k, rfl⟩
  have hw2_s0 : w₂ ∉ s0 := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw2 ⟨k, rfl⟩
  have hw1_ins : w₁ ∉ insert w₂ s0 := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hw12, hw1_s0⟩
  have hs0_card : s0.card = n - 1 := by
    dsimp [s0]
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have ht_card : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem hw1_ins, Finset.card_insert_of_notMem hw2_s0, hs0_card]
    omega
  have ht_clique : G.IsClique (t : Set V) := by
    intro u hu v hv huv
    simp only [t, s0, Finset.coe_insert, Finset.coe_image, Finset.coe_erase, Finset.coe_univ,
      Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hu hv
    rcases hu with rfl | rfl | ⟨k₁, hk₁, rfl⟩
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact absurd rfl huv
      · exact hadj
      · exact hnone.1 k₂ hk₂
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact hadj.symm
      · exact absurd rfl huv
      · exact hnone.2 k₂ hk₂
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact (hnone.1 k₁ hk₁).symm
      · exact (hnone.2 k₁ hk₁).symm
      · exact hc ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ huv
  have hne : G.cliqueNum ≠ 0 := by omega
  have hle := ht_clique.card_le_cliqueNum_of_ne_zero hne
  rw [ht_card, hclique] at hle
  omega

end CliqueExtraction

section Conj12Core

variable {S : Type*} [SemigroupWithZero S]

/-- Port of the purely algebraic core of Conjecture 1.2 from
`lefttosolve2/open-math-agents` `proofs/arxiv-2506.16919.lean` (credit: @BYhwang-code);
in the original: From a triangle and an element `n` with `n * s ∈ {0, n}`, get two distinct nonzero
elements different from `n`, annihilating each other and annihilated by `n`. -/
theorem tri (hc : ∀ a b : S, a * b = b * a) (n : S)
    (hn : ∀ s, n * s = 0 ∨ n * s = n) (t1 t2 t3 : S)
    (h10 : t1 ≠ 0) (h20 : t2 ≠ 0) (h30 : t3 ≠ 0)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e12 : t1 * t2 = 0) (e13 : t1 * t3 = 0) (e23 : t2 * t3 = 0) :
    ∃ p q : S, p ≠ q ∧ p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0 ∧ n * p = 0 ∧ n * q = 0 ∧ p ≠ n ∧ q ≠ n := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  by_cases a1 : t1 = n
  · exact ⟨t2, t3, h23, h20, h30, e23, by rw [← a1]; exact e12, by rw [← a1]; exact e13,
      fun h => h12 (a1.trans h.symm), fun h => h13 (a1.trans h.symm)⟩
  by_cases a2 : t2 = n
  · exact ⟨t1, t3, h13, h10, h30, e13, by rw [← a2, hc]; exact e12, by rw [← a2]; exact e23,
      a1, fun h => h23 (a2.trans h.symm)⟩
  by_cases a3 : t3 = n
  · exact ⟨t1, t2, h12, h10, h20, e12, by rw [← a3, hc]; exact e13, by rw [← a3, hc]; exact e23,
      a1, a2⟩
  have k : ∀ s t, n * s = n → s * t = 0 → n * t = 0 := fun s t h h' => by
    calc n * t = n * s * t := by rw [h]
      _ = 0 := by rw [mul_assoc, h', mul_zero]
  rcases hn t1 with h | h
  · rcases hn t2 with h' | h'
    · exact ⟨t1, t2, h12, h10, h20, e12, h, h', a1, a2⟩
    · exact ⟨t1, t3, h13, h10, h30, e13, h, k _ _ h' e23, a1, a3⟩
  · exact ⟨t2, t3, h23, h20, h30, e23, k _ _ h e12, k _ _ h e13, a2, a3⟩

/-- The abstract contradiction. -/
theorem core (hc : ∀ a b : S, a * b = b * a)
    (hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u)
    (n m y z p q : S)
    (hn0 : n ≠ 0) (hn : ∀ s, n * s = 0 ∨ n * s = n)
    (hnm : ∀ w, w * n = 0 → w * m = 0 → w = 0 ∨ w = n ∨ w = m)
    (hny : ∀ w, w * n = 0 → w * y = 0 → w = 0 ∨ w = n ∨ w = y)
    (hzm : z * m = 0) (hzy : z * y = n) (hzn : z * n ≠ 0) (hyn : y * n = 0)
    (hpq : p ≠ q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq0 : p * q = 0)
    (hnp : n * p = 0) (hnq : n * q = 0) (hpn : p ≠ n) (hqn : q ≠ n) : False := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  have hqp0 := (hc _ _).trans hpq0
  have hpn0 := (hc _ _).trans hnp
  have hqn0 := (hc _ _).trans hnq
  have gm : ∀ p q : S, p ≠ q → q ≠ 0 → q ≠ n → q * n = 0 → q * p = 0 → p ≠ m := by
    intro p q hpq hq0 hqn hqn0 hqp0 h
    rcases hnm q hqn0 (by rw [← h]; exact hqp0) with h1 | h1 | h1
    · exact hq0 h1
    · exact hqn h1
    · exact hpq (h.trans h1.symm)
  have hpm := gm p q hpq hq0 hqn hqn0 hqp0
  have hqm := gm q p hpq.symm hp0 hpn hpn0 hpq0
  -- complements of p and q
  obtain ⟨f, hf0, hfp, hpf, hOf⟩ := hcomp p hp0 ⟨q, hq0, hpq0⟩
  obtain ⟨g, hg0, hgq, hqg, hOg⟩ := hcomp q hq0 ⟨p, hp0, hqp0⟩
  have gf : ∀ p q f : S, p ≠ q → q ≠ 0 → q ≠ n → q * p = 0 → q * n = 0 → n * p = 0 → p ≠ n →
      (∀ w, w * p = 0 → w * f = 0 → w = 0 ∨ w = p ∨ w = f) → n * f = n := by
    intro p q f hpq hq0 hqn hqp0 hqn0 hnp hpn hOf
    rcases hn f with h | h
    · exfalso
      rcases hOf n hnp h with h1 | h1 | h1
      · exact hn0 h1
      · exact hpn h1.symm
      · rcases hOf q hqp0 (by rw [← h1]; exact hqn0) with h2 | h2 | h2
        · exact hq0 h2
        · exact hpq h2.symm
        · exact hqn (h2.trans h1.symm)
    · exact h
  have hnf := gf p q f hpq hq0 hqn hqp0 hqn0 hnp hpn hOf
  have hng := gf q p g hpq.symm hp0 hpn hpq0 hpn0 hnq hqn hOg
  have hpg : p * g ≠ 0 := by
    intro h
    rcases hOg p hpq0 h with h1 | h1 | h1
    · exact hp0 h1
    · exact hpq h1
    · have h2 : n * g = 0 := by rw [← h1]; exact hnp
      rw [hng] at h2
      exact hn0 h2
  -- z kills p and q
  have gz : ∀ p q f : S, p * q = 0 → q ≠ 0 → q ≠ n → q ≠ m → n * p = 0 → q * n = 0 → p * f = 0 →
      n * f = n → z * p = 0 := by
    intro p q f hpq0 hq0 hqn hqm hnp hqn0 hpf hnf
    have e1 : z * p * n = 0 := by
      rw [show z * p * n = z * (n * p) by ac_rfl, hnp, mul_zero]
    have e2 : z * p * m = 0 := by
      rw [show z * p * m = p * (z * m) by ac_rfl, hzm, mul_zero]
    rcases hnm (z * p) e1 e2 with h | h | h
    · exact h
    · exfalso
      have h2 : z * p * f = 0 := by
        rw [show z * p * f = z * (p * f) by ac_rfl, hpf, mul_zero]
      rw [h, hnf] at h2
      exact hn0 h2
    · exfalso
      have e3 : q * (z * p) = 0 := by
        rw [show q * (z * p) = z * (p * q) by ac_rfl, hpq0, mul_zero]
      rw [h] at e3
      rcases hnm q hqn0 e3 with h2 | h2 | h2
      · exact hq0 h2
      · exact hqn h2
      · exact hqm h2
  have hzp := gz p q f hpq0 hq0 hqn hqm hnp hqn0 hpf hnf
  have hzq := gz q p g hqp0 hp0 hpn hpm hnq hpn0 hqg hng
  -- y * g = n
  have hyg : y * g = n := by
    by_contra hne
    have hzi : z * (y * g) = n := by
      rw [show z * (y * g) = z * y * g by ac_rfl, hzy, hng]
    have hi0 : y * g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hzi
      exact hn0 hzi.symm
    have hin : y * g * n = 0 := by
      rw [show y * g * n = g * (y * n) by ac_rfl, hyn, mul_zero]
    have hni := (hc _ _).trans hin
    have hiq : y * g * q = 0 := by
      rw [show y * g * q = y * (q * g) by ac_rfl, hqg, mul_zero]
    have hqi := (hc _ _).trans hiq
    have hiq' : y * g ≠ q := by
      intro h
      rw [h, hzq] at hzi
      exact hn0 hzi.symm
    obtain ⟨u, hu0, hui, hiu, hOu⟩ := hcomp (y * g) hi0 ⟨n, hn0, hin⟩
    rcases hn u with h | h
    · rcases hOu n hni h with h1 | h1 | h1
      · exact hn0 h1
      · exact hne h1.symm
      · rcases hOu q hqi (by rw [← h1]; exact hqn0) with h2 | h2 | h2
        · exact hq0 h2
        · exact hiq' h2.symm
        · exact hqn (h2.trans h1.symm)
    · have h2 : z * (y * g) * u = 0 := by
        rw [show z * (y * g) * u = z * (y * g * u) by ac_rfl, hiu, mul_zero]
      rw [hzi, h] at h2
      exact hn0 h2
  -- final contradiction through p * g
  have e1 : p * g * n = 0 := by
    rw [show p * g * n = g * (n * p) by ac_rfl, hnp, mul_zero]
  have e2 : p * g * y = 0 := by
    rw [show p * g * y = y * g * p by ac_rfl, hyg, hnp]
  have e3 : z * (p * g) = 0 := by
    rw [show z * (p * g) = z * p * g by ac_rfl, hzp, zero_mul]
  rcases hny (p * g) e1 e2 with h | h | h
  · exact hpg h
  · rw [h] at e3
    exact hzn e3
  · rw [h, hzy] at e3
    exact hn0 e3

/-- One inclusion of neighbourhoods, at the level of the semigroup. -/
theorem key (hc : ∀ a b : S, a * b = b * a)
    (hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u)
    (t1 t2 t3 : S) (h10 : t1 ≠ 0) (h20 : t2 ≠ 0) (h30 : t3 ≠ 0)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e12 : t1 * t2 = 0) (e13 : t1 * t3 = 0) (e23 : t2 * t3 = 0)
    (A B C X : S) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0) (hX0 : X ≠ 0)
    (hAB : A * B = 0) (hAC : A * C = 0) (hBneC : B ≠ C) (hAneC : A ≠ C)
    (hOab : ∀ w, w * A = 0 → w * B = 0 → w = 0 ∨ w = A ∨ w = B)
    (hOac : ∀ w, w * A = 0 → w * C = 0 → w = 0 ∨ w = A ∨ w = C)
    (hXB : X ≠ B) (hBX : B * X = 0) : C ≠ X ∧ C * X = 0 := by
  have : Std.Commutative (fun a b : S => a * b) := ⟨hc⟩
  by_contra hneg
  have hCA := (hc _ _).trans hAC
  have hXB0 := (hc _ _).trans hBX
  have hBC : B * C ≠ 0 := by
    intro h
    rcases hOab C hCA ((hc _ _).trans h) with h1 | h1 | h1
    · exact hC0 h1
    · exact hAneC h1.symm
    · exact hBneC h1.symm
  have hXC : X * C ≠ 0 := by
    intro h
    apply hneg
    refine ⟨?_, (hc _ _).trans h⟩
    intro e
    apply hBC
    rw [e]
    exact hBX
  have hXA : X * A ≠ 0 := by
    intro h
    rcases hOab X h hXB0 with h1 | h1 | h1
    · exact hX0 h1
    · apply hXC
      rw [h1]
      exact hAC
    · exact hXB h1
  have e1 : X * C * A = 0 := by
    rw [show X * C * A = X * (A * C) by ac_rfl, hAC, mul_zero]
  have e2 : X * C * B = 0 := by
    rw [show X * C * B = C * (B * X) by ac_rfl, hBX, mul_zero]
  rcases hOab (X * C) e1 e2 with hxc | hxc | hxc
  · exact hXC hxc
  · -- case x * c = a : the element n is a
    have hA2 : A * A = 0 := by
      calc A * A = X * C * A := by rw [hxc]
        _ = 0 := e1
    have hn : ∀ s, A * s = 0 ∨ A * s = A := by
      intro s
      have f1 : A * s * A = 0 := by
        rw [show A * s * A = s * (A * A) by ac_rfl, hA2, mul_zero]
      have f2 : A * s * B = 0 := by
        rw [show A * s * B = s * (A * B) by ac_rfl, hAB, mul_zero]
      have f3 : A * s * C = 0 := by
        rw [show A * s * C = s * (A * C) by ac_rfl, hAC, mul_zero]
      rcases hOab (A * s) f1 f2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases hOac (A * s) f1 f3 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd (h.symm.trans h') hBneC
    obtain ⟨p, q, hpq, hp0, hq0, hpq0, hnp, hnq, hpn, hqn⟩ :=
      tri hc A hn t1 t2 t3 h10 h20 h30 h12 h13 h23 e12 e13 e23
    exact core hc hcomp A B C X p q hA0 hn hOab hOac hXB0 hxc hXA hCA
      hpq hp0 hq0 hpq0 hnp hnq hpn hqn
  · -- case x * c = b : the element n is b
    have hB2 : B * B = 0 := by
      calc B * B = X * C * B := by rw [hxc]
        _ = 0 := e2
    have hn : ∀ s, B * s = 0 ∨ B * s = B := by
      intro s
      have f1 : B * s * A = 0 := by
        rw [show B * s * A = s * (A * B) by ac_rfl, hAB, mul_zero]
      have f2 : B * s * B = 0 := by
        rw [show B * s * B = s * (B * B) by ac_rfl, hB2, mul_zero]
      rcases hOab (B * s) f1 f2 with h | h | h
      · exact Or.inl h
      · exfalso
        apply hXA
        rw [← h, show X * (B * s) = s * (B * X) by ac_rfl, hBX, mul_zero]
      · exact Or.inr h
    have hOba : ∀ w, w * B = 0 → w * A = 0 → w = 0 ∨ w = B ∨ w = A := by
      intro w h1 h2
      rcases hOab w h2 h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hObx : ∀ w, w * B = 0 → w * X = 0 → w = 0 ∨ w = B ∨ w = X := by
      obtain ⟨h, hh0, hhx, hxh, hOh⟩ := hcomp X hX0 ⟨B, hB0, hXB0⟩
      rcases hn h with e | e
      · rcases hOh B hBX e with h1 | h1 | h1
        · exact absurd h1 hB0
        · exact absurd h1.symm hXB
        · intro w k1 k2
          rcases hOh w k2 (by rw [← h1]; exact k1) with k | k | k
          · exact Or.inl k
          · exact Or.inr (Or.inr k)
          · exact Or.inr (Or.inl (k.trans h1.symm))
      · exfalso
        have k : X * C * h = 0 := by
          rw [show X * C * h = C * (X * h) by ac_rfl, hxh, mul_zero]
        rw [hxc, e] at k
        exact hB0 k
    have hCX := (hc _ _).trans hxc
    have hCB : C * B ≠ 0 := by rw [hc]; exact hBC
    obtain ⟨p, q, hpq, hp0, hq0, hpq0, hnp, hnq, hpn, hqn⟩ :=
      tri hc B hn t1 t2 t3 h10 h20 h30 h12 h13 h23 e12 e13 e23
    exact core hc hcomp B A X C p q hB0 hn hOba hObx hCA hCX hCB hXB0
      hpq hp0 hq0 hpq0 hnp hnq hpn hqn

/-- Adjacency in `Semigroup.zeroDivisorGraph S` at the level of the semigroup. -/
theorem zdg_adj_iff_val {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]
    (a b : Semigroup.nonZeroZeroDivisors S) :
    (Semigroup.zeroDivisorGraph S).Adj a b ↔ (a : S) ≠ (b : S) ∧ (a : S) * (b : S) = 0 :=
  Semigroup.zeroDivisorGraph_adj_iff_val_ne

/-- What `G.IsOrthogonal a b` says at the level of the semigroup. -/
theorem orth_elim {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]
    {a b : Semigroup.nonZeroZeroDivisors S}
    (h : (Semigroup.zeroDivisorGraph S).IsOrthogonal a b) :
    (a : S) ≠ (b : S) ∧ (a : S) * (b : S) = 0 ∧
      ∀ w : S, w * (a : S) = 0 → w * (b : S) = 0 → w = 0 ∨ w = (a : S) ∨ w = (b : S) := by
  obtain ⟨hadj, hno⟩ := h
  rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne] at hadj
  refine ⟨hadj.1, hadj.2, fun w h1 h2 ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hw0 : w ≠ 0 := fun e ↦ hcon.1 e
  have hwa : w ≠ (a : S) := fun e ↦ hcon.2.1 e
  have hwb : w ≠ (b : S) := fun e ↦ hcon.2.2 e
  have ha0 : (a : S) ≠ 0 := a.2.1
  have hmem : w ∈ Semigroup.nonZeroZeroDivisors S := ⟨hw0, (b : S), b.2.1, h2⟩
  apply hno ⟨w, hmem⟩
  constructor
  · rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne]
    exact ⟨fun e ↦ hwa e.symm, by rw [mul_comm' (a : S) w]; exact h1⟩
  · rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne]
    exact ⟨fun e ↦ hwb e.symm, by rw [mul_comm' (b : S) w]; exact h2⟩

/-- **Conjecture 1.2 without `[Finite S]`** (Bender et al. 2024): a complemented
zero-divisor graph `G(S)` with `3 <= G.cliqueNum` is uniquely complemented.
The triangle is extracted from `3 <= cliqueNum` with no finiteness assumption:
if every clique had size at most `2`, then `cliqueNum <= 2`. -/
theorem isUniquelyComplemented_of_isComplemented {S : Type*} [SemigroupWithZero S]
    [IsMulCommutative S]
    (hC : (Semigroup.zeroDivisorGraph S).IsComplemented)
    (h3 : 3 ≤ (Semigroup.zeroDivisorGraph S).cliqueNum) :
    (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented := by
  classical
  have hc : ∀ a b : S, a * b = b * a := fun a b ↦ mul_comm' a b
  -- complements at the level of the semigroup
  have hcomp : ∀ v : S, v ≠ 0 → (∃ w, w ≠ 0 ∧ v * w = 0) →
      ∃ u, u ≠ 0 ∧ u ≠ v ∧ v * u = 0 ∧
        ∀ w, w * v = 0 → w * u = 0 → w = 0 ∨ w = v ∨ w = u := by
    intro v hv0 hv
    obtain ⟨u, hu⟩ := hC ⟨v, hv0, hv⟩
    obtain ⟨hne, hmul, hO⟩ := orth_elim hu
    exact ⟨(u : S), u.2.1, fun e ↦ hne e.symm, hmul, hO⟩
  -- a triangle, with no finiteness assumption
  obtain ⟨c, hc3⟩ := exists_nClique_zeroDivisorGraph (G := Semigroup.zeroDivisorGraph S)
    (n := (Semigroup.zeroDivisorGraph S).cliqueNum) rfl
  have ht : ∃ t1 t2 t3 : Semigroup.nonZeroZeroDivisors S,
      t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
      (Semigroup.zeroDivisorGraph S).Adj t1 t2 ∧
      (Semigroup.zeroDivisorGraph S).Adj t1 t3 ∧
      (Semigroup.zeroDivisorGraph S).Adj t2 t3 := by
    let N := (Semigroup.zeroDivisorGraph S).cliqueNum
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro hEq
      have : i0.val = i1.val := congrArg Fin.val hEq
      simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by
      intro hEq
      have : i0.val = i2.val := congrArg Fin.val hEq
      simp [i0, i1, i2] at this
    have h12 : i1 ≠ i2 := by
      intro hEq
      have : i1.val = i2.val := congrArg Fin.val hEq
      simp [i0, i1, i2] at this
    refine ⟨c i0, c i1, c i2, c.injective.ne h01, c.injective.ne h02, c.injective.ne h12, ?_, ?_, ?_⟩
    · exact hc3 ⟨i0, rfl⟩ ⟨i1, rfl⟩ (c.injective.ne h01)
    · exact hc3 ⟨i0, rfl⟩ ⟨i2, rfl⟩ (c.injective.ne h02)
    · exact hc3 ⟨i1, rfl⟩ ⟨i2, rfl⟩ (c.injective.ne h12)
  obtain ⟨t1, t2, t3, h12_, h13_, h23_, a12_, a13_, a23_⟩ := ht
  rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne] at a12_ a13_ a23_
  refine ⟨hC, ?_⟩
  have incl : ∀ a b c' : Semigroup.nonZeroZeroDivisors S, b ≠ c' →
      (Semigroup.zeroDivisorGraph S).IsOrthogonal a b →
      (Semigroup.zeroDivisorGraph S).IsOrthogonal a c' →
      ∀ x, (Semigroup.zeroDivisorGraph S).Adj b x →
        (Semigroup.zeroDivisorGraph S).Adj c' x := by
    intro a b c' hbc oab oac x hbx
    obtain ⟨-, hAB, hOab⟩ := orth_elim oab
    obtain ⟨hAneC, hAC, hOac⟩ := orth_elim oac
    rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne] at hbx ⊢
    exact key hc hcomp (t1 : S) (t2 : S) (t3 : S) t1.2.1 t2.2.1 t3.2.1 a12_.1 a13_.1 a23_.1
      a12_.2 a13_.2 a23_.2 (a : S) (b : S) (c' : S) (x : S) a.2.1 b.2.1 c'.2.1 x.2.1
      hAB hAC (fun e ↦ hbc (Subtype.ext e)) hAneC hOab hOac (fun e ↦ hbx.1 e.symm) hbx.2
  intro a b c' oab oac
  ext x
  by_cases hbc : b = c'
  · subst hbc
    exact ⟨fun h ↦ h, fun h ↦ h⟩
  · exact ⟨incl a b c' hbc oab oac x, incl a c' b (fun e ↦ hbc e.symm) oac oab x⟩

end Conj12Core

end ZdgConj11
