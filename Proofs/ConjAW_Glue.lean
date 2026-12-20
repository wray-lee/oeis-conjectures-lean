import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Glue layer for the general-alpha construction

Pure graph theory, independent of alpha: near-perfect matchings on `Fin w`,
connectivity of the interface graphs `Good`, the graph obtained by gluing
`M` junctions through through-hyperedges `TH`, the three auxiliary lemmas,
and the main criterion `glued_single_cycle_iff`. A letter model only has to
supply `R`/`L`/`TH` for each letter and verify the two conditions in
`GlueData`.

Notes on the choices made here:

- `Pairing w` stores a total involution `σ` whose unique fixed point is the
  specified `free` point. By `modEq_one`, the number of fixed points forces
  `w ≡ 1 [MOD 2]`; in particular, a pairing with a free point cannot exist
  for even `w`. This matches the odd letter width `w = 2m+1`.
- `Good X Y` is connectivity of the union graph `U X Y`, together with the
  fact (forced by connectivity and the degree conditions, see `good_ne`)
  that the two free points differ. Multiple edges can only occur on a
  2-cycle `a = X.σ b`, `b = Y.σ a` (or everywhere when `X = Y`); then `U` is
  already disconnected for `w ≥ 3`, so the simple-graph and multigraph
  readings agree. Conclusions that use only `U` edges, such as
  `cycle_component_isolated`, are unaffected.
- `IsSingleCycle` means that the glued graph has a Hamiltonian cycle walk;
  `isSingleCycle_iff` gives the equivalent degree-plus-connectivity form.
  The assumption `w ≥ 3` keeps this notion of a cycle non-degenerate.
- In `glued_single_cycle_iff`, `TH` must be compatible with `R`/`L`: the two
  ends of `TH j` are exactly `free (L j)` and `free (R (next j))`. This is
  the endpoint structure used in the proof: the only edges leaving junction
  `j` are `TH j` at `free (R j)` and `TH (j-1)` at `free (L j)`.
  Compatibility is the `thfree` field of `GlueData`, discharged by the
  letter model. Isolation of the cycle components of `U` in the glued graph
  is stated in `cycle_component_isolated`; after subdividing `TH` edges,
  multiple edges disappear there.
- The cases `M = 1` and equal free points are handled inside the same
  proofs: in `hamiltonian_walk`, `M = 1` is a separate branch closing
  `seg 0` against `(halfWalk 0).reverse`, while `M ≥ 2` uses induction
  along the chain plus one final step; if the free points coincide,
  `odd_degree_points` gives `mdeg = 0` at that point and
  `cycle_component_isolated` covers the remaining components.

Design (graph encoding, chosen for later instantiation by a letter model):

- Junction vertices are `Fin M × Fin w`. Each through-hyperedge `TH j` is
  not taken as a single edge; instead it is subdivided by a new vertex
  `Sum.inr j`, giving two half-edges `fL j - j` and `j - fR (next j)`.
  For `M = 1` both ends lie in the same junction and a single edge would be
  a loop, which `SimpleGraph` forbids; for `M = 2` the two through-edges
  would be parallel multiple edges and collapse to one edge, dropping
  degrees by one. After subdivision both cases are simple graphs with
  honest degrees. The letter model still uses the hyperedge
  `TH j = (free (L j), free (R (next j)))`; subdivision is only the glue
  layer encoding and does not change `Good`.
- `U X Y` is the `fromEdgeSet` simple graph whose edge set is the union of
  the `σX` and `σY` edges (as `Sym2`), and `G` is the analogous
  `fromEdgeSet` junction graph. Degrees are computed with
  `degree`/`neighborFinset`; pointwise bounds are `u_degree_le_mdeg`,
  `g_degree_inl_le`, and `g_degree_inr`.
-/

namespace ConjAW

open Finset SimpleGraph

variable {m w : ℕ}

/-- A near-perfect matching on `Fin w`: a total involution `σ` whose fixed points are exactly the specified `free` point. The `free` point has degree 0 in the matching graph; every other point is matched to `σ x`. -/
structure Pairing (w : ℕ) where
  σ : Fin w → Fin w
  free : Fin w
  hσinv : Function.Involutive σ
  hfixed : ∀ x : Fin w, σ x = x ↔ x = free
  hfree : σ free = free

namespace Pairing

variable {p : Pairing w}

/-- Pairing moves every non-free point: `x ≠ free → σ x ≠ x`. -/
theorem ne_self_of_ne_free {x : Fin w} (hx : x ≠ p.free) : p.σ x ≠ x :=
  fun h => hx ((p.hfixed x).mp h)

/-- The free point is unique: `σ x = x → x = free`. -/
theorem eq_free_of_self {x : Fin w} (h : p.σ x = x) : x = p.free := (p.hfixed x).mp h

/-- Pairing preserves being non-free: `x ≠ free → σ x ≠ free`. -/
theorem ne_free_of_ne_free {x : Fin w} (hx : x ≠ p.free) : p.σ x ≠ p.free := by
  intro h
  apply hx
  have h2 : p.σ (p.σ x) = x := p.hσinv x
  rw [h, p.hfree] at h2
  exact h2.symm

/-- Non-freeness after pairing (equivalent form): `σ x ≠ free ↔ x ≠ free`. -/
theorem ne_free_iff {x : Fin w} : p.σ x ≠ p.free ↔ x ≠ p.free := by
  constructor
  · intro h hx
    apply h
    rw [hx, p.hfree]
  · exact p.ne_free_of_ne_free

lemma σ_injective : Function.Injective p.σ := p.hσinv.injective

lemma σ_bijective : Function.Bijective p.σ := p.hσinv.bijective

/-- The fixed points of `σ` are exactly `free` (set form, for use with `card_fixedPoints_modEq`). -/
theorem fixedPoints_eq : Function.fixedPoints p.σ = {p.free} := by
  ext x
  exact p.hfixed x

/-- The fixed-point subtype has cardinality 1. -/
theorem card_fixedPoints_eq_one :
    Fintype.card (Function.fixedPoints p.σ) = 1 := by
  have h : Fintype.card (Function.fixedPoints p.σ) = #({p.free} : Finset (Fin w)) :=
    Fintype.card_of_finset' {p.free} (fun x => by
      simp only [Finset.mem_singleton, Function.mem_fixedPoints]
      exact (p.hfixed x).symm)
  rw [h]
  simp

/-- Parity constraint: `w ≡ 1 [MOD 2]` (no near-perfect matching with a free point exists for even `w`). From `Equiv.Perm.card_fixedPoints_modEq` with `σ^[2^1] = id`: `card (Fin w) ≡ card (fixedPoints σ) [MOD 2]`. -/
theorem modEq_one (p : Pairing w) : w ≡ 1 [MOD 2] := by
  classical
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := p.σ) (p := 2) (n := 1)
    (Function.involutive_iff_iter_2_eq_id.mp p.hσinv)
  rw [Fintype.card_fin, p.card_fixedPoints_eq_one] at hmod
  exact hmod

end Pairing

/-! ## Interface union graph `U` and `Good` -/

variable {X Y : Pairing w}

/-- Simple-graph version of the interface multigraph union: the edge set is the union of the `σX` and `σY` edges (fixed edges `σ a = a` vanish automatically in `fromEdgeSet`). -/
def U (X Y : Pairing w) : SimpleGraph (Fin w) :=
  SimpleGraph.fromEdgeSet
    ((Finset.univ.image fun a : Fin w => Sym2.mk (X.σ a) a) ∪
      (Finset.univ.image fun a : Fin w => Sym2.mk (Y.σ a) a) : Set (Sym2 (Fin w)))

/-- Adjacency in `U X Y`: `a ~ b` iff `a ≠ b` and (`b = X.σ a` or `b = Y.σ a`). -/
theorem u_adj {a b : Fin w} :
    (U X Y).Adj a b ↔ a ≠ b ∧ (b = X.σ a ∨ b = Y.σ a) := by
  classical
  unfold U
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hmem, hab⟩
    refine ⟨hab, ?_⟩
    simp only [Set.mem_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hmem
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hmem
    · left
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
      · have hca : c = X.σ a := by
          have h := congrArg X.σ h1
          rw [X.hσinv] at h
          exact h
        rw [← h2, hca]
      · have hσ : X.σ c = b := h1
        have ha : c = a := h2
        rw [ha] at hσ
        exact hσ.symm
    · right
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
      · have hca : c = Y.σ a := by
          have h := congrArg Y.σ h1
          rw [Y.hσinv] at h
          exact h
        rw [← h2, hca]
      · have hσ : Y.σ c = b := h1
        have ha : c = a := h2
        rw [ha] at hσ
        exact hσ.symm
  · rintro ⟨hab, h | h⟩
    · refine ⟨?_, hab⟩
      apply Set.mem_union_left
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      refine ⟨a, ?_⟩
      rw [h, Sym2.eq_swap]
    · refine ⟨?_, hab⟩
      apply Set.mem_union_right
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      refine ⟨a, ?_⟩
      rw [h, Sym2.eq_swap]

/-- `LocallyFinite` instance for arbitrary graphs on `Fin w` (neighbor sets are finite). -/
noncomputable instance locallyFinite_fin (G : SimpleGraph (Fin w)) : G.LocallyFinite :=
  fun _ => Fintype.ofFinite _

/-- Neighbors of `a` in `U X Y` are exactly the points of `{X.σ a, Y.σ a}` different from `a`. -/
theorem u_neighborFinset (a : Fin w) :
    (U X Y).neighborFinset a = ({X.σ a, Y.σ a} : Finset (Fin w)).filter (· ≠ a) := by
  ext b
  simp only [SimpleGraph.mem_neighborFinset, u_adj, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hab, h | h⟩
    · exact ⟨Or.inl h, fun hn => hab hn.symm⟩
    · exact ⟨Or.inr h, fun hn => hab hn.symm⟩
  · rintro ⟨h | h, hab⟩
    · exact ⟨fun hn => hab hn.symm, Or.inl h⟩
    · exact ⟨fun hn => hab hn.symm, Or.inr h⟩

/-- Multiplicity degree in `U X Y`: each side `X`, `Y` counted once. The simple-graph `degree` counts 1 when `X.σ a = Y.σ a`, so a separate `mdeg` is needed. -/
def mdeg (X Y : Pairing w) (a : Fin w) : ℕ :=
  (if X.σ a ≠ a then 1 else 0) + (if Y.σ a ≠ a then 1 else 0)

/-- Multiplicity degree versus free points: `X.σ a ≠ a ↔ a ≠ X.free`. -/
theorem mdeg_eq (a : Fin w) :
    mdeg X Y a = (if a ≠ X.free then 1 else 0) + (if a ≠ Y.free then 1 else 0) := by
  unfold mdeg
  have h1 : (if X.σ a ≠ a then (1 : ℕ) else 0) = (if a ≠ X.free then 1 else 0) := by
    by_cases h : X.σ a ≠ a
    · have hn : a ≠ X.free := fun he => h (by rw [he]; exact X.hfree)
      rw [if_pos h, if_pos hn]
    · have hs : X.σ a = a := not_not.mp h
      have he : a = X.free := (X.hfixed a).mp hs
      rw [if_neg h, if_neg (fun hn => hn he)]
  have h2 : (if Y.σ a ≠ a then (1 : ℕ) else 0) = (if a ≠ Y.free then 1 else 0) := by
    by_cases h : Y.σ a ≠ a
    · have hn : a ≠ Y.free := fun he => h (by rw [he]; exact Y.hfree)
      rw [if_pos h, if_pos hn]
    · have hs : Y.σ a = a := not_not.mp h
      have he : a = Y.free := (Y.hfixed a).mp hs
      rw [if_neg h, if_neg (fun hn => hn he)]
  rw [h1, h2]

/-- **Auxiliary lemma `odd_degree_points`**: the odd-multiplicity-degree points of `U X Y` are exactly the two free points (if they coincide, that point has multiplicity degree 0). -/
theorem odd_degree_points (a : Fin w) :
    Odd (mdeg X Y a) ↔ (a = X.free ∧ X.free ≠ Y.free) ∨ (a = Y.free ∧ X.free ≠ Y.free) := by
  rw [mdeg_eq]
  by_cases hX : a = X.free
  · by_cases hY : a = Y.free
    · have heq : X.free = Y.free := by rw [← hX, hY]
      have h1 : (if a ≠ X.free then (1 : ℕ) else 0) = 0 := by simp [hX]
      have h2 : (if a ≠ Y.free then (1 : ℕ) else 0) = 0 := by simp [hY]
      rw [h1, h2]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h
        rcases h with ⟨_, hne⟩ | ⟨_, hne⟩
        · exact absurd heq hne
        · exact absurd heq hne
    · have hne : X.free ≠ Y.free := by
        intro h; exact hY (hX.trans h)
      have h1 : (if a ≠ X.free then (1 : ℕ) else 0) = 0 := by simp [hX]
      have h2 : (if a ≠ Y.free then (1 : ℕ) else 0) = 1 := by simp [hY]
      rw [h1, h2]
      constructor
      · intro _
        exact Or.inl ⟨hX, hne⟩
      · intro _
        exact ⟨0, by norm_num⟩
  · by_cases hY : a = Y.free
    · have hne : X.free ≠ Y.free := by
        intro h; exact hX (h ▸ hY)
      have h1 : (if a ≠ X.free then (1 : ℕ) else 0) = 1 := by simp [hX]
      have h2 : (if a ≠ Y.free then (1 : ℕ) else 0) = 0 := by simp [hY]
      rw [h1, h2]
      constructor
      · intro _
        exact Or.inr ⟨hY, hne⟩
      · intro _
        exact ⟨0, by norm_num⟩
    · have h1 : (if a ≠ X.free then (1 : ℕ) else 0) = 1 := by simp [hX]
      have h2 : (if a ≠ Y.free then (1 : ℕ) else 0) = 1 := by simp [hY]
      rw [h1, h2]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := h
        omega
      · intro h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hX
        · exact absurd h hY

/-! ## `Good` and alternating walks -/

/-- Interface predicate `Good X Y`: `U X Y` is connected (for `w ≥ 1` the two free points must also differ; this follows from connectivity and degrees, see `good_ne`). -/
def Good (X Y : Pairing w) : Prop := (U X Y).Preconnected

/-- `Good` forces the free points to differ (`w ≥ 3` gives another point; `w ≥ 2` suffices, since for `w = 1` the two free points coincide): if `X.free = Y.free`, that point has degree 0 in `U` and reaches no other point. -/
theorem good_ne {X Y : Pairing w} (hw : 2 ≤ w) (h : Good X Y) : X.free ≠ Y.free := by
  intro heq
  obtain ⟨a, ha⟩ : ∃ a : Fin w, a ≠ X.free := by
    by_cases h0 : (⟨0, by omega⟩ : Fin w) ≠ X.free
    · exact ⟨⟨0, by omega⟩, h0⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h1
      have hv0 : X.free.val = 0 := by
        have := congrArg Fin.val (not_not.mp h0)
        simpa using this.symm
      have hv1 : X.free.val = 1 := by
        have := congrArg Fin.val h1
        simpa using this.symm
      omega
  have hdeg : (U X Y).degree X.free = 0 := by
    have hs1 : X.σ X.free = X.free := X.hfree
    have hs2 : Y.σ X.free = X.free := by rw [heq]; exact Y.hfree
    have hset : ({X.σ X.free, Y.σ X.free} : Finset (Fin w)).filter (· ≠ X.free) = ∅ := by
      rw [hs1, hs2]
      simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, u_neighborFinset, hset]
    simp
  have hreach := h X.free a
  have hpos : 0 < (U X Y).degree X.free := by
    have hne : X.free ≠ a := fun hh => ha hh.symm
    exact SimpleGraph.Reachable.degree_pos_left hne hreach
  omega

/-- One alternating step is realized by adjacency when it moves: if `wale a = X.σ a` and `X.σ a ≠ a`, then `a` is adjacent in `U` to `X.σ a`. -/
theorem adj_wale_left {a : Fin w} (h : X.σ a ≠ a) : (U X Y).Adj a (X.σ a) := by
  rw [u_adj]
  exact ⟨fun hh => h hh.symm, Or.inl rfl⟩

theorem adj_wale_right {a : Fin w} (h : Y.σ a ≠ a) : (U X Y).Adj a (Y.σ a) := by
  rw [u_adj]
  exact ⟨fun hh => h hh.symm, Or.inr rfl⟩

/-- One step of the alternating walk: even steps apply `σX`, odd steps apply `σY` (see the iterated definition below). -/
def altStep (X Y : Pairing w) (k : ℕ) (a : Fin w) : Fin w :=
  if Even k then X.σ a else Y.σ a

/-- The alternating point sequence after `n` steps. -/
def altSeq (X Y : Pairing w) (a : Fin w) : ℕ → Fin w
  | 0 => a
  | n + 1 => altStep X Y n (altSeq X Y a n)

/-- Adjacency along the alternating walk: each step is adjacent in `U X Y`, unless it has reached the corresponding free point and stalls; stalling only occurs at free points, since `σ a ≠ a` for non-free `a`. -/
theorem altSeq_adj (X Y : Pairing w) (a : Fin w) (n : ℕ) (h : altStep X Y n (altSeq X Y a n) ≠ altSeq X Y a n) :
    (U X Y).Adj (altSeq X Y a n) (altSeq X Y a (n + 1)) := by
  have hdef : altSeq X Y a (n + 1) = altStep X Y n (altSeq X Y a n) := rfl
  rw [hdef]
  by_cases he : Even n
  · have hs : X.σ (altSeq X Y a n) ≠ altSeq X Y a n := by
      intro hh
      apply h
      unfold altStep
      rw [if_pos he, hh]
    have hstep : altStep X Y n (altSeq X Y a n) = X.σ (altSeq X Y a n) := by
      unfold altStep
      rw [if_pos he]
    rw [hstep]
    exact adj_wale_left hs
  · have hs : Y.σ (altSeq X Y a n) ≠ altSeq X Y a n := by
      intro hh
      apply h
      unfold altStep
      rw [if_neg he, hh]
    have hstep : altStep X Y n (altSeq X Y a n) = Y.σ (altSeq X Y a n) := by
      unfold altStep
      rw [if_neg he]
    rw [hstep]
    exact adj_wale_right hs

/-- The two-step alternation `Y.σ ∘ X.σ` is a bijection (composite of two involutions); note `(YX)² ≠ id` unless `X` and `Y` commute, so periodicity of the alternating walk is handled through the cycle decomposition of `wale`, and involutivity is not asserted here. -/
theorem wale_bijective {X Y : Pairing w} :
    Function.Bijective (fun x => Y.σ (X.σ x)) :=
  ⟨Y.σ_injective.comp X.σ_injective,
    Y.σ_bijective.2.comp X.σ_bijective.2⟩

/-! ## Glued graph and `GlueData` -/

variable {m : ℕ} {R' L' : Fin m → Pairing w}

/-- Gluing data: `R`/`L`/`TH` for each letter, with compatibility. `TH j` is the hyperedge `(thL₀ j, thR₀ j)`; `thfree` requires its ends to be exactly `free (L j)` and `free (R (next j))` (the endpoint structure used in the forward proof). `hthne` requires the hyperedge to be non-degenerate (distinct ends). -/
structure GlueData (m w : ℕ) where
  R : Fin m → Pairing w
  L : Fin m → Pairing w
  thL₀ : Fin m → Fin w
  thR₀ : Fin m → Fin w
  thfreeL : ∀ j, thL₀ j = (L j).free
  thfreeR : ∀ j, thR₀ j = (R (finRotate m j)).free
  hthne : ∀ j, thL₀ j ≠ thR₀ j

variable (D : GlueData m w)

/-- Edge set of the glued graph: `R`/`L` edges inside junctions (fixed edges vanish automatically) plus the subdivision half-edges. -/
def gEdges (D : GlueData m w) : Set (Sym2 (Fin m × Fin w ⊕ Fin m)) :=
  (⋃ j : Fin m, ⋃ x : Fin w, {Sym2.mk (Sum.inl (j, x)) (Sum.inl (j, (D.R j).σ x))}) ∪
  (⋃ j : Fin m, ⋃ x : Fin w, {Sym2.mk (Sum.inl (j, x)) (Sum.inl (j, (D.L j).σ x))}) ∪
  (⋃ j : Fin m, {Sym2.mk (Sum.inl (j, D.thL₀ j)) (Sum.inr j)}) ∪
  (⋃ j : Fin m, {Sym2.mk (Sum.inr j) (Sum.inl (finRotate m j, D.thR₀ j))})

/-- The glued graph: `fromEdgeSet` of `gEdges`. -/
def G (D : GlueData m w) : SimpleGraph (Fin m × Fin w ⊕ Fin m) :=
  SimpleGraph.fromEdgeSet (gEdges D)

/-- Edge membership inside a junction: an edge of `gEdges` joining two `inl` points lies in a single junction and comes from `σ` of `R` or `L` (the two orientations are unified by involutivity as `y = σ x`). -/
theorem mem_gEdges_inl_inl {j k : Fin m} {x y : Fin w}
    (h : Sym2.mk (Sum.inl (j, x)) (Sum.inl (k, y)) ∈ gEdges D) :
    j = k ∧ (y = (D.R j).σ x ∨ y = (D.L j).σ x) := by
  unfold gEdges at h
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨j', x', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · have e1 := Sum.inl.inj_iff.mp h1
      have e2 := Sum.inl.inj_iff.mp h2
      have hj : j = j' := congrArg Prod.fst e1
      have hy : y = (D.R j').σ x' := congrArg Prod.snd e2
      have hx : x = x' := congrArg Prod.snd e1
      refine ⟨hj.trans (congrArg Prod.fst e2).symm, Or.inl ?_⟩
      rw [hy, hx, hj]
    · have e1 := Sum.inl.inj_iff.mp h1
      have e2 := Sum.inl.inj_iff.mp h2
      have hj : j = j' := congrArg Prod.fst e1
      have hy : y = x' := congrArg Prod.snd e2
      have hx : (D.R j').σ x' = x := (congrArg Prod.snd e1).symm
      refine ⟨hj.trans (congrArg Prod.fst e2).symm, Or.inl ?_⟩
      rw [hy, hj, ← hx, (D.R j').hσinv x']
  · obtain ⟨j', x', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · have e1 := Sum.inl.inj_iff.mp h1
      have e2 := Sum.inl.inj_iff.mp h2
      have hj : j = j' := congrArg Prod.fst e1
      have hy : y = (D.L j').σ x' := congrArg Prod.snd e2
      have hx : x = x' := congrArg Prod.snd e1
      refine ⟨hj.trans (congrArg Prod.fst e2).symm, Or.inr ?_⟩
      rw [hy, hx, hj]
    · have e1 := Sum.inl.inj_iff.mp h1
      have e2 := Sum.inl.inj_iff.mp h2
      have hj : j = j' := congrArg Prod.fst e1
      have hy : y = x' := congrArg Prod.snd e2
      have hx : (D.L j').σ x' = x := (congrArg Prod.snd e1).symm
      refine ⟨hj.trans (congrArg Prod.fst e2).symm, Or.inr ?_⟩
      rw [hy, hj, ← hx, (D.L j').hσinv x']
  · obtain ⟨j', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h1 Sum.inl_ne_inr
  · obtain ⟨j', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd h2 Sum.inl_ne_inr

/-- Edge membership at a subdivision vertex: an edge of `gEdges` containing `Sum.inr j` is one of the two half-edges of `TH j`. -/
theorem mem_gEdges_inr {j : Fin m} {v : Fin m × Fin w ⊕ Fin m}
    (h : Sym2.mk (Sum.inr j) v ∈ gEdges D) :
    v = Sum.inl (j, D.thL₀ j) ∨ v = Sum.inl (finRotate m j, D.thR₀ j) := by
  unfold gEdges at h
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨j', x', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
  · obtain ⟨j', x', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
  · obtain ⟨j', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · exact absurd h1 (by simp)
    · have hj : j = j' := Sum.inr.inj_iff.mp h1
      exact Or.inl (by rw [h2, hj])
  · obtain ⟨j', hc⟩ := h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · have hj : j = j' := Sum.inr.inj_iff.mp h1
      exact Or.inr (by rw [h2, hj])
    · exact absurd h1 (by simp)

/-- Adjacency inside a junction: points in the same junction are adjacent via `σ` of `R` or `L`. -/
theorem g_adj_inl {j : Fin m} {x y : Fin w} :
    (G D).Adj (Sum.inl (j, x)) (Sum.inl (j, y)) ↔
      x ≠ y ∧ (y = (D.R j).σ x ∨ y = (D.L j).σ x) := by
  classical
  constructor
  · intro hadj
    unfold G at hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨hmem, hne⟩ := hadj
    refine ⟨?_, (mem_gEdges_inl_inl D hmem).2⟩
    intro hxy
    exact hne (by rw [hxy])
  · rintro ⟨hxy, h | h⟩
    · unfold G gEdges
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, ?_⟩
      · apply Set.mem_union_left
        apply Set.mem_union_left
        apply Set.mem_union_left
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨x, by
          rw [h]; exact Set.mem_singleton_iff.mpr rfl⟩⟩
      · intro he
        exact hxy (congrArg Prod.snd (Sum.inl.inj_iff.mp he))
    · unfold G gEdges
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, ?_⟩
      · apply Set.mem_union_left
        apply Set.mem_union_left
        apply Set.mem_union_right
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨x, by
          rw [h]; exact Set.mem_singleton_iff.mpr rfl⟩⟩
      · intro he
        exact hxy (congrArg Prod.snd (Sum.inl.inj_iff.mp he))

/-- Adjacency at a subdivision vertex: `Sum.inr j` is adjacent only to the two endpoints. -/
theorem g_adj_inr {j : Fin m} {v : Fin m × Fin w ⊕ Fin m} :
    (G D).Adj (Sum.inr j) v ↔
      v = Sum.inl (j, D.thL₀ j) ∨ v = Sum.inl (finRotate m j, D.thR₀ j) := by
  classical
  constructor
  · intro hadj
    unfold G at hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact mem_gEdges_inr D hadj.1
  · rintro (rfl | rfl)
    · unfold G gEdges
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, by simp⟩
      exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j,
        Set.mem_singleton_iff.mpr Sym2.eq_swap⟩))
    · unfold G gEdges
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, by simp⟩
      apply Set.mem_union_right
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_singleton_iff.mpr rfl⟩

/-- No adjacency between different junctions, except through subdivision half-edges: two `inl` points in distinct junctions are non-adjacent. -/
theorem g_adj_inl_inl_ne {j k : Fin m} {x y : Fin w} (h : j ≠ k) :
    ¬ (G D).Adj (Sum.inl (j, x)) (Sum.inl (k, y)) := by
  intro hadj
  unfold G at hadj
  rw [SimpleGraph.fromEdgeSet_adj] at hadj
  exact h (mem_gEdges_inl_inl D hadj.1).1

/-- Neighbor sets are finite on `Fin m × Fin w ⊕ Fin m`. -/
noncomputable instance locallyFinite_g (H : SimpleGraph (Fin m × Fin w ⊕ Fin m)) :
    H.LocallyFinite :=
  fun _ => Fintype.ofFinite _

/-- Neighbors of a subdivision vertex are exactly the two endpoints of `TH j` (distinct by `hthne`). -/
theorem g_neighborFinset_inr {D : GlueData m w} (j : Fin m) :
    (G D).neighborFinset (Sum.inr j) =
      {Sum.inl (j, D.thL₀ j), Sum.inl (finRotate m j, D.thR₀ j)} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, g_adj_inr D, Finset.mem_insert, Finset.mem_singleton]

/-- Every subdivision vertex has degree 2. -/
theorem g_degree_inr {D : GlueData m w} (j : Fin m) : (G D).degree (Sum.inr j) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, g_neighborFinset_inr j]
  rw [Finset.card_pair]
  intro h
  have e := Sum.inl.inj h
  have h1 : j = finRotate m j := congrArg Prod.fst e
  have h2 : D.thL₀ j = D.thR₀ j := congrArg Prod.snd e
  exact D.hthne j h2

theorem g_adj_general {D : GlueData m w} {a b : Fin m × Fin w ⊕ Fin m} (h : (G D).Adj a b) :
    (∃ j x y, a = Sum.inl (j, x) ∧ b = Sum.inl (j, y) ∧
      (y = (D.R j).σ x ∨ y = (D.L j).σ x)) ∨
    (∃ j, a = Sum.inr j ∧ (b = Sum.inl (j, D.thL₀ j) ∨
      b = Sum.inl (finRotate m j, D.thR₀ j))) ∨
    (∃ j, a = Sum.inl (j, D.thL₀ j) ∧ b = Sum.inr j) ∨
    (∃ j, a = Sum.inl (finRotate m j, D.thR₀ j) ∧ b = Sum.inr j) := by
  classical
  have hmem : Sym2.mk a b ∈ gEdges D :=
    ((SimpleGraph.fromEdgeSet_adj (s := gEdges D)).mp h).1
  unfold gEdges at hmem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at hmem
  rcases hmem with ((hmem | hmem) | hmem) | hmem
  · obtain ⟨j', x', hc⟩ := hmem
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · refine Or.inl ⟨j', x', (D.R j').σ x', h1, by rw [h2], Or.inl rfl⟩
    · refine Or.inl ⟨j', (D.R j').σ x', x', by rw [h1], h2, Or.inl ?_⟩
      rw [(D.R j').hσinv x']
  · obtain ⟨j', x', hc⟩ := hmem
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · refine Or.inl ⟨j', x', (D.L j').σ x', h1, by rw [h2], Or.inr rfl⟩
    · refine Or.inl ⟨j', (D.L j').σ x', x', by rw [h1], h2, Or.inr ?_⟩
      rw [(D.L j').hσinv x']
  · obtain ⟨j', hc⟩ := hmem
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · refine Or.inr (Or.inr (Or.inl ⟨j', h1, h2⟩))
    · refine Or.inr (Or.inl ⟨j', h1, Or.inl h2⟩)
  · obtain ⟨j', hc⟩ := hmem
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hc
    · refine Or.inr (Or.inl ⟨j', h1, Or.inr h2⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨j', h1, h2⟩))

/-- `IsSingleCycle G`: there is a Hamiltonian cycle walk spanning the whole graph. -/
def IsSingleCycle (D : GlueData m w) : Prop :=
  ∃ (a : Fin m × Fin w ⊕ Fin m) (p : (G D).Walk a a), p.IsHamiltonianCycle

/-- Neighbors of `inr` vertices in `G` are defined through half-edges; this records that the `toSubgraph` neighbors of a Hamiltonian cycle walk are contained in the `G` neighbors (used for the degree lower bound). -/
theorem toSubgraph_neighbor_subset {D : GlueData m w} {a : Fin m × Fin w ⊕ Fin m}
    {p : (G D).Walk a a} (hp : p.IsCycle) (v : Fin m × Fin w ⊕ Fin m)
    (hv : v ∈ p.support) :
    p.toSubgraph.neighborSet v ⊆ (G D).neighborSet v := by
  intro w hw
  simp only [SimpleGraph.mem_neighborSet] at hw ⊢
  have h2 := (SimpleGraph.Walk.toSubgraph_adj_iff p).mp hw
  obtain ⟨i, hi, hil⟩ := h2
  have hadj := SimpleGraph.Walk.adj_getVert_succ p hil
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact hadj
  · rw [← h1, ← h2]
    exact hadj.symm

/-- Degree bound at junction points in `G`: always at most 2. Same-junction `U` neighbors number at most `mdeg` (≤ 2), and half-edges contribute exactly at the free points where the corresponding term vanishes. -/
theorem g_degree_inl_le {D : GlueData m w} (j : Fin m) (x : Fin w) :
    (G D).degree (Sum.inl (j, x)) ≤ 2 := by
  classical
  -- Finset of same-junction neighbors (the `U` neighbors)
  set T : Finset (Fin w) := ({(D.R j).σ x, (D.L j).σ x} : Finset (Fin w)).filter (· ≠ x) with hT
  have hsub : (G D).neighborSet (Sum.inl (j, x)) ⊆
      ((fun b => Sum.inl (j, b)) '' (T : Set (Fin w))) ∪
        (if x = D.thL₀ j then {Sum.inr j} else ∅) ∪
        (if ∃ k, finRotate m k = j ∧ x = D.thR₀ k then
          {Sum.inr ((finRotate m).symm j)} else ∅) := by
    intro v hv
    simp only [SimpleGraph.mem_neighborSet] at hv
    rcases g_adj_general hv with h | h | h | h
    · obtain ⟨j', x', y', ha, hb, hy⟩ := h
      have e := Sum.inl.inj_iff.mp ha
      have hj : j' = j := (congrArg Prod.fst e).symm
      have hx : x = x' := congrArg Prod.snd e
      rw [hj] at hy hb
      apply Set.mem_union_left
      apply Set.mem_union_left
      refine ⟨y', ?_, hb.symm⟩
      simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hy with hy | hy
      · rw [← hx] at hy
        refine ⟨Or.inl hy, ?_⟩
        intro hy2
        rw [hb, hy2] at hv
        exact (G D).irrefl hv
      · rw [← hx] at hy
        refine ⟨Or.inr hy, ?_⟩
        intro hy2
        rw [hb, hy2] at hv
        exact (G D).irrefl hv
    · obtain ⟨j', ha, hb⟩ := h
      exact absurd ha Sum.inl_ne_inr
    · obtain ⟨j', ha, hb⟩ := h
      have e2 := Sum.inl.inj_iff.mp ha
      have hj : j = j' := congrArg Prod.fst e2
      have hx : x = D.thL₀ j' := congrArg Prod.snd e2
      subst hj
      apply Set.mem_union_left
      apply Set.mem_union_right
      rw [if_pos hx]
      exact Set.mem_singleton_iff.mpr hb
    · obtain ⟨j', ha, hb⟩ := h
      have e2 := Sum.inl.inj_iff.mp ha
      have hjj : j = finRotate m j' := congrArg Prod.fst e2
      have hjx : x = D.thR₀ j' := congrArg Prod.snd e2
      apply Set.mem_union_right
      rw [if_pos ⟨j', hjj.symm, hjx⟩]
      have hsymm : (finRotate m).symm j = j' :=
        (Equiv.symm_apply_eq (e := finRotate m)).mpr hjj
      rw [hsymm]
      exact Set.mem_singleton_iff.mpr hb
  have hcardT : T.card ≤ (if x ≠ (D.R j).free then 1 else 0) + (if x ≠ (D.L j).free then 1 else 0) := by
    have heq : T = (if x ≠ (D.R j).free then {(D.R j).σ x} else ∅) ∪
        (if x ≠ (D.L j).free then {(D.L j).σ x} else ∅) := by
      ext b
      simp only [hT, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      by_cases hfxR : x = (D.R j).free <;> by_cases hfxL : x = (D.L j).free
      · have hfixR : (D.R j).σ x = x := by rw [hfxR]; exact (D.R j).hfree
        have hfixL : (D.L j).σ x = x := by rw [hfxL]; exact (D.L j).hfree
        rw [if_neg (by simp [hfxR]), if_neg (by simp [hfxL])]
        simp only [Finset.notMem_empty, or_false, false_or]
        constructor
        · rintro ⟨hb | hb, hbx⟩
          · exact absurd (hb ▸ hbx) (by simp [hfixR])
          · exact absurd (hb ▸ hbx) (by simp [hfixL])
        · intro hb
          exact absurd hb (by simp)
      · have hfixR : (D.R j).σ x = x := by rw [hfxR]; exact (D.R j).hfree
        rw [if_neg (by simp [hfxR]), if_pos hfxL]
        simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        constructor
        · rintro ⟨hb | hb, hbx⟩
          · exact absurd (hb ▸ hbx) (by simp [hfixR])
          · exact hb
        · rintro hb
          refine ⟨Or.inr hb, ?_⟩
          intro hbx
          exact absurd hbx (by rw [hb]; exact (D.L j).ne_self_of_ne_free hfxL)
      · have hfixL : (D.L j).σ x = x := by rw [hfxL]; exact (D.L j).hfree
        rw [if_pos hfxR, if_neg (by simp [hfxL])]
        simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        constructor
        · rintro ⟨hb | hb, hbx⟩
          · exact hb
          · exact absurd (hb ▸ hbx) (by simp [hfixL])
        · rintro hb
          refine ⟨Or.inl hb, ?_⟩
          intro hbx
          exact absurd hbx (by rw [hb]; exact (D.R j).ne_self_of_ne_free hfxR)
      · rw [if_pos hfxR, if_pos hfxL]
        simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        constructor
        · rintro ⟨hb | hb, hbx⟩
          · exact Or.inl hb
          · exact Or.inr hb
        · rintro (hb | hb)
          · refine ⟨Or.inl hb, ?_⟩
            rw [hb]
            exact (D.R j).ne_self_of_ne_free hfxR
          · refine ⟨Or.inr hb, ?_⟩
            rw [hb]
            exact (D.L j).ne_self_of_ne_free hfxL
    rw [heq]
    have hle := Finset.card_union_le
      (if x ≠ (D.R j).free then {(D.R j).σ x} else (∅ : Finset (Fin w)))
      (if x ≠ (D.L j).free then {(D.L j).σ x} else (∅ : Finset (Fin w)))
    by_cases hA : x ≠ (D.R j).free <;> by_cases hB : x ≠ (D.L j).free <;>
      simp [hA, hB] at hle ⊢ <;> omega
  rw [← SimpleGraph.ncard_neighborSet]
  refine le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) ?_
  refine le_trans (Set.ncard_union_le _ _) ?_
  have him : ((fun b : Fin w => (Sum.inl (j, b) : Fin m × Fin w ⊕ Fin m)) '' (T : Set (Fin w))).ncard = T.card := by
    rw [Set.ncard_image_of_injective _ (f := fun b : Fin w => (Sum.inl (j, b) : Fin m × Fin w ⊕ Fin m)) (s := (T : Set (Fin w)))]
    · rw [Set.ncard_eq_toFinset_card']
      simp
    · intro a b hab
      exact congrArg Prod.snd (Sum.inl.inj hab)
  have hunion := Set.ncard_union_le
    (if x = D.thL₀ j then {Sum.inr j} else (∅ : Set (Fin m × Fin w ⊕ Fin m)))
    (if ∃ k, finRotate m k = j ∧ x = D.thR₀ k then
      {Sum.inr ((finRotate m).symm j)} else (∅ : Set (Fin m × Fin w ⊕ Fin m)))
  have hhalfL : (if x = D.thL₀ j then (1 : ℕ) else 0) =
      (if x = (D.L j).free then 1 else 0) := by rw [D.thfreeL j]
  have hhalfR : (if ∃ k, finRotate m k = j ∧ x = D.thR₀ k then (1 : ℕ) else 0) =
      (if x = (D.R j).free then 1 else 0) := by
    by_cases hex : ∃ k, finRotate m k = j ∧ x = D.thR₀ k
    · rw [if_pos hex]
      obtain ⟨k, hk1, hk2⟩ := hex
      rw [if_pos]
      rw [hk2, D.thfreeR k, hk1]
    · rw [if_neg hex]
      have hne : x ≠ (D.R j).free := by
        intro hfreex
        apply hex
        refine ⟨(finRotate m).symm j, Equiv.apply_symm_apply (finRotate m) j, ?_⟩
        rw [hfreex, D.thfreeR]
        congr 2
        exact (Equiv.apply_symm_apply (finRotate m) j).symm
      rw [if_neg hne]
  refine le_trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _) ?_
  have hif1 : (if x = D.thL₀ j then {Sum.inr j}
      else (∅ : Set (Fin m × Fin w ⊕ Fin m))).ncard ≤
      (if x = D.thL₀ j then 1 else 0) := by
    by_cases h1 : x = D.thL₀ j <;> simp [h1]
  have hif2 : (if ∃ k, finRotate m k = j ∧ x = D.thR₀ k then
        {Sum.inr ((finRotate m).symm j)}
      else (∅ : Set (Fin m × Fin w ⊕ Fin m))).ncard ≤
      (if ∃ k, finRotate m k = j ∧ x = D.thR₀ k then 1 else 0) := by
    by_cases h2 : ∃ k, finRotate m k = j ∧ x = D.thR₀ k
    · rw [if_pos h2, if_pos h2]
      simp
    · rw [if_neg h2, if_neg h2]
      simp
  rw [him]
  by_cases hRf : x = (D.R j).free <;> by_cases hLf : x = (D.L j).free
  · have e1 : (if x ≠ (D.R j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hRf])]
    have e2 : (if x ≠ (D.L j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hLf])]
    have e3 : (if x = (D.R j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hRf]
    have e4 : (if x = (D.L j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hLf]
    rw [e1, e2] at hcardT
    rw [hhalfL, e4] at hif1
    rw [hhalfR, e3] at hif2
    omega
  · have e1 : (if x ≠ (D.R j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hRf])]
    have e2 : (if x ≠ (D.L j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hLf]
    have e3 : (if x = (D.R j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hRf]
    have e4 : (if x = (D.L j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg hLf]
    rw [e1, e2] at hcardT
    rw [hhalfL, e4] at hif1
    rw [hhalfR, e3] at hif2
    omega
  · have e1 : (if x ≠ (D.R j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hRf]
    have e2 : (if x ≠ (D.L j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hLf])]
    have e3 : (if x = (D.R j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg hRf]
    have e4 : (if x = (D.L j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hLf]
    rw [e1, e2] at hcardT
    rw [hhalfL, e4] at hif1
    rw [hhalfR, e3] at hif2
    omega
  · have e1 : (if x ≠ (D.R j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hRf]
    have e2 : (if x ≠ (D.L j).free then (1 : ℕ) else 0) = 1 := by rw [if_pos hLf]
    have e3 : (if x = (D.R j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg hRf]
    have e4 : (if x = (D.L j).free then (1 : ℕ) else 0) = 0 := by rw [if_neg hLf]
    rw [e1, e2] at hcardT
    rw [hhalfL, e4] at hif1
    rw [hhalfR, e3] at hif2
    omega

/-- `IsSingleCycle` is equivalent to the degree condition plus connectivity (for `w ≥ 3`, `m ≥ 1`). -/
theorem isSingleCycle_iff (hm : 1 ≤ m) (hw : 3 ≤ w) :
    IsSingleCycle D ↔ (∀ v, (G D).degree v = 2) ∧ (G D).Preconnected := by
  classical
  constructor
  · rintro ⟨a, p, hp⟩
    refine ⟨fun v => ?_, fun u v => ?_⟩
    · have hv : v ∈ p.support := hp.mem_support v
      have htwo : (p.toSubgraph.neighborSet v).ncard = 2 :=
        SimpleGraph.Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two hp.isCycle hv
      have hge : 2 ≤ (G D).degree v := by
        rw [← SimpleGraph.ncard_neighborSet]
        have hle2 := Set.ncard_le_ncard (toSubgraph_neighbor_subset hp.isCycle v hv)
        rw [htwo] at hle2
        exact hle2
      have hle : (G D).degree v ≤ 2 := by
        rcases v with ⟨j, x⟩ | j
        · exact g_degree_inl_le j x
        · rw [g_degree_inr j]
      omega
    · exact hp.connected.preconnected u v
  · rintro ⟨hdeg, hpre⟩
    have hcyc : (G D).IsCycles := by
      intro v hv
      rw [SimpleGraph.ncard_neighborSet, hdeg v]
    obtain ⟨a⟩ : Nonempty (Fin m × Fin w ⊕ Fin m) :=
      ⟨Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    let c := (G D).connectedComponentMk a
    have ha : a ∈ c.supp := rfl
    have hnbr : ((G D).neighborSet a).Nonempty := by
      have hcard : ((G D).neighborSet a).ncard = 2 := by
        rw [SimpleGraph.ncard_neighborSet, hdeg a]
      exact Set.nonempty_of_ncard_ne_zero (by rw [hcard]; norm_num)
    obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hnbr
    refine ⟨a, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun v => ?_⟩⟩
    rw [← Walk.mem_verts_toSubgraph, hv, ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq).mpr (hpre v a)

/- The degenerate case `w = 1` has no separate statement in this file: there the subdivided cycle in `G` degenerates and the meaning of `IsSingleCycle` differs from the case `w ≥ 3`. The case `M = 1` required by the criterion is covered by the degenerate `j` loop in `hamiltonian_walk`. -/


/-! ## Auxiliary lemma `cycle_component_isolated` and segment covering -/

/-- Simple degree in `U X Y`: the cardinality of the neighbor Finset (≤ `mdeg`). -/
theorem u_degree_card (a : Fin w) :
    (U X Y).degree a =
      (({X.σ a, Y.σ a} : Finset (Fin w)).filter (· ≠ a)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, u_neighborFinset]

/-- Simple degree of `a` in `U X Y` is at most `mdeg X Y a`. -/
theorem u_degree_le_mdeg (a : Fin w) : (U X Y).degree a ≤ mdeg X Y a := by
  rw [u_degree_card, mdeg_eq]
  have heq : (({X.σ a, Y.σ a} : Finset (Fin w)).filter (· ≠ a)) =
      (if a ≠ X.free then {X.σ a} else ∅) ∪ (if a ≠ Y.free then {Y.σ a} else ∅) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    by_cases hfx : a = X.free <;> by_cases hfy : a = Y.free
    · have hfixX : X.σ a = a := by rw [hfx]; exact X.hfree
      have hfixY : Y.σ a = a := by rw [hfy]; exact Y.hfree
      rw [if_neg (by simp [hfx]), if_neg (by simp [hfy])]
      simp only [Finset.notMem_empty, or_false, false_or]
      constructor
      · rintro ⟨hb | hb, hbx⟩
        · exact absurd (hb ▸ hbx) (by simp [hfixX])
        · exact absurd (hb ▸ hbx) (by simp [hfixY])
      · intro hb
        exact absurd hb (by simp)
    · have hfixX : X.σ a = a := by rw [hfx]; exact X.hfree
      rw [if_neg (by simp [hfx]), if_pos hfy]
      simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
      constructor
      · rintro ⟨hb | hb, hbx⟩
        · exact absurd (hb ▸ hbx) (by simp [hfixX])
        · exact hb
      · rintro hb
        refine ⟨Or.inr hb, ?_⟩
        intro hbx
        exact (Y.ne_self_of_ne_free hfy) (hb.symm.trans hbx)
    · have hfixY : Y.σ a = a := by rw [hfy]; exact Y.hfree
      rw [if_pos hfx, if_neg (by simp [hfy])]
      simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
      constructor
      · rintro ⟨hb | hb, hbx⟩
        · exact hb
        · exact absurd (hb ▸ hbx) (by simp [hfixY])
      · rintro hb
        refine ⟨Or.inl hb, ?_⟩
        intro hbx
        exact (X.ne_self_of_ne_free hfx) (hb.symm.trans hbx)
    · rw [if_pos hfx, if_pos hfy]
      simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
      constructor
      · rintro ⟨hb | hb, hbx⟩
        · exact Or.inl hb
        · exact Or.inr hb
      · rintro (hb | hb)
        · refine ⟨Or.inl hb, ?_⟩
          rw [hb]
          exact X.ne_self_of_ne_free hfx
        · refine ⟨Or.inr hb, ?_⟩
          rw [hb]
          exact Y.ne_self_of_ne_free hfy
  rw [heq]
  have hle := Finset.card_union_le
    (if a ≠ X.free then {X.σ a} else (∅ : Finset (Fin w)))
    (if a ≠ Y.free then {Y.σ a} else (∅ : Finset (Fin w)))
  by_cases hA : a ≠ X.free <;> by_cases hB : a ≠ Y.free <;>
    simp [hA, hB] at hle ⊢ <;> omega

/-- **Auxiliary lemma `cycle_component_isolated`**: a cycle component of `U (R j) (L (next j))` (a connected component containing neither free endpoint) has no edges to the outside in the glued graph `G`: every `G` edge from a point of the component stays inside the same junction. -/
theorem cycle_component_isolated {D : GlueData m w} (j : Fin m)
    (C : (U (D.R j) (D.L j)).ConnectedComponent)
    (hC : ∀ x, x ∈ C.supp → x ≠ (D.L j).free ∧ x ≠ (D.R j).free)
    {x : Fin w} (hx : x ∈ C.supp) {v : Fin m × Fin w ⊕ Fin m}
    (h : (G D).Adj (Sum.inl (j, x)) v) :
    ∃ y, y ∈ C.supp ∧ v = Sum.inl (j, y) := by
  classical
  obtain ⟨hneL, hneR⟩ := hC x hx
  rcases g_adj_general h with hcase | hcase | hcase | hcase
  · obtain ⟨j', x', y', ha, hb, hy⟩ := hcase
    have e := Sum.inl.inj_iff.mp ha
    have hj : j' = j := (congrArg Prod.fst e).symm
    have hx' : x = x' := congrArg Prod.snd e
    rw [hj] at hy hb
    refine ⟨y', ?_, hb⟩
    have hadjU : (U (D.R j) (D.L j)).Adj x y' := by
      rw [u_adj]
      rw [← hx'] at hy
      rcases hy with hy | hy
      · exact ⟨fun hh => absurd (hy.symm.trans hh.symm) ((D.R j).ne_self_of_ne_free hneR), Or.inl hy⟩
      · exact ⟨fun hh => absurd (hy.symm.trans hh.symm) ((D.L j).ne_self_of_ne_free hneL), Or.inr hy⟩
    exact (C.mem_supp_congr_adj hadjU).mp hx
  · obtain ⟨j', ha, hb⟩ := hcase
    exact absurd ha Sum.inl_ne_inr
  · obtain ⟨j', ha, hb⟩ := hcase
    have e := Sum.inl.inj_iff.mp ha
    have hj : j = j' := congrArg Prod.fst e
    have hxth : x = D.thL₀ j' := congrArg Prod.snd e
    rw [hxth, D.thfreeL j'] at hneL
    subst hj
    exact absurd rfl hneL
  · obtain ⟨j', ha, hb⟩ := hcase
    have e := Sum.inl.inj_iff.mp ha
    have hj : j = finRotate m j' := congrArg Prod.fst e
    have hxth : x = D.thR₀ j' := congrArg Prod.snd e
    have hfree : x = (D.R j).free := by
      rw [hxth, D.thfreeR j', ← hj]
    exact absurd hfree.symm (Ne.symm hneR)


/-- Segment covering: in the `U X Y` of a `Good X Y` interface, the support of any path from `X.free` to `Y.free` covers all vertices. Interior points have exactly two path neighbors and endpoints have `U` degree at most 1; the first boundary-crossing edge of a path from an outside point to `X.free` gives a contradiction. -/
theorem seg_path_cover {X Y : Pairing w} (hgood : Good X Y) (hw : 3 ≤ w)
    {p : (U X Y).Walk X.free Y.free} (hp : p.IsPath) :
    ∀ z : Fin w, z ∈ p.support := by
  classical
  have hneXY : X.free ≠ Y.free := good_ne (by omega) hgood
  intro z
  by_contra hz
  obtain ⟨q, hq⟩ := (hgood z X.free).exists_isPath
  have hex : ∃ i, i ≤ q.length ∧ q.getVert i ∈ p.support := by
    refine ⟨q.length, le_refl _, ?_⟩
    rw [Walk.getVert_length]
    exact p.start_mem_support
  obtain ⟨i0, hi0le, hi0mem, hi0min⟩ : ∃ i, i ≤ q.length ∧ q.getVert i ∈ p.support ∧
      ∀ j < i, ¬(j ≤ q.length ∧ q.getVert j ∈ p.support) := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjP =>
      absurd (Nat.find_min' hex hjP) (by omega)⟩
  have hi0pos : 0 < i0 := by
    by_contra h0
    push_neg at h0
    have hi00 : i0 = 0 := by omega
    rw [hi00, Walk.getVert_zero] at hi0mem
    exact hz hi0mem
  have hprev : q.getVert (i0 - 1) ∉ p.support := by
    intro hmem
    exact hi0min (i0 - 1) (by omega) ⟨by omega, hmem⟩
  -- b := q.getVert i0 (inside p), c := q.getVert (i0-1) (outside p), edge c-b
  set b := q.getVert i0 with hbdef
  obtain ⟨i1, hi1eq, hi1le⟩ := (Walk.mem_support_iff_exists_getVert).mp hi0mem
  have hadjcb : (U X Y).Adj (q.getVert (i0 - 1)) b := by
    have h := q.adj_getVert_succ (i := i0 - 1) (by omega)
    rw [show i0 - 1 + 1 = i0 by omega] at h
    exact h
  -- Neighbors of b along p: at most 1 at an endpoint, exactly 2 in the interior; plus c (not in p.support)
  -- If b is not an endpoint: b has at least the three distinct U neighbors {p.getVert (i1-1), p.getVert (i1+1), c}
  -- If b is an endpoint: b has at least two U neighbors, its p-neighbor and c
  have hdeg_b : (U X Y).degree b ≤ if b = X.free ∨ b = Y.free then 1 else 2 := by
    have hle := u_degree_le_mdeg (X := X) (Y := Y) b
    rw [mdeg_eq] at hle
    by_cases hbX : b = X.free
    · rw [if_pos (Or.inl hbX)]
      have e1 : (if b ≠ X.free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hbX])]
      by_cases hbY : b = Y.free
      · exact absurd hbX (fun h => hneXY (hbX.symm.trans hbY))
      · have e2 : (if b ≠ Y.free then (1 : ℕ) else 0) = 1 := by rw [if_pos hbY]
        rw [e1, e2] at hle
        omega
    · by_cases hbY : b = Y.free
      · rw [if_pos (Or.inr hbY)]
        have e2 : (if b ≠ Y.free then (1 : ℕ) else 0) = 0 := by rw [if_neg (by simp [hbY])]
        have e1 : (if b ≠ X.free then (1 : ℕ) else 0) = 1 := by rw [if_pos hbX]
        rw [e1, e2] at hle
        omega
      · rw [if_neg (fun h => h.elim hbX hbY)]
        have e1 : (if b ≠ X.free then (1 : ℕ) else 0) = 1 := by rw [if_pos hbX]
        have e2 : (if b ≠ Y.free then (1 : ℕ) else 0) = 1 := by rw [if_pos hbY]
        rw [e1, e2] at hle
        omega
  -- Distinctness of the p-neighbors (via getVert_injOn)
  have hple : p.length < Fintype.card (Fin w) := hp.length_lt
  by_cases hbend : b = X.free ∨ b = Y.free
  · -- b is an endpoint: p has a neighbor inside (p is nontrivial: X.free ≠ Y.free implies length ≥ 1)
    have hplen : 0 < p.length := by
      by_contra h0
      push_neg at h0
      have hlen0 : p.length = 0 := by omega
      have hEq : X.free = Y.free := by
        have h2 := Walk.getVert_length p
        rw [hlen0, Walk.getVert_zero] at h2
        exact h2
      exact hneXY hEq
    -- Take d, the neighbor of b along p (endpoints have one)
    obtain ⟨d, hd_ne, hd_adj, hd_in⟩ : ∃ d : Fin w, d ≠ b ∧ (U X Y).Adj b d ∧ d ∈ p.support := by
      rcases hbend with hbX | hbY
      · -- b = X.free = getVert 0, neighbor getVert 1
        have hb0 : b = p.getVert 0 := by rw [hbX]; exact (Walk.getVert_zero p).symm
        refine ⟨p.getVert 1, ?_, ?_, p.getVert_mem_support 1⟩
        · intro hcontra
          have hinj := hp.getVert_injOn (show (0 : ℕ) ∈ {i | i ≤ p.length} by simp)
            (show (1 : ℕ) ∈ {i | i ≤ p.length} by show 1 ≤ p.length; omega)
            (by rw [← hb0, ← hcontra])
          omega
        · rw [hb0]
          exact p.adj_getVert_succ (by omega)
      · have hbL : b = p.getVert p.length := by rw [hbY]; exact (Walk.getVert_length p).symm
        refine ⟨p.getVert (p.length - 1), ?_, ?_, p.getVert_mem_support (p.length - 1)⟩
        · intro hcontra
          have hinj := hp.getVert_injOn (show (p.length : ℕ) ∈ {i | i ≤ p.length} by simp)
            (show (p.length - 1 : ℕ) ∈ {i | i ≤ p.length} by show p.length - 1 ≤ p.length; omega)
            (by rw [← hbL, ← hcontra])
          omega
        · have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
          rw [show p.length - 1 + 1 = p.length by omega] at h
          rw [hbL]
          exact h.symm
    -- Three distinct points: d, the p-neighbor of b, and the outside neighbor c = q.getVert (i0-1)
    have hcard : 2 ≤ (U X Y).degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({d, q.getVert (i0 - 1)} : Finset (Fin w)) ⊆ (U X Y).neighborFinset b := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [SimpleGraph.mem_neighborFinset]
        rcases ht with rfl | rfl
        · exact hd_adj
        · exact hadjcb.symm
      have hne2 : d ≠ q.getVert (i0 - 1) := by
        intro hcontra
        apply hprev
        rw [← hcontra]
        exact hd_in
      calc 2 = ({d, q.getVert (i0 - 1)} : Finset (Fin w)).card := by
              rw [Finset.card_pair hne2]
        _ ≤ ((U X Y).neighborFinset b).card := Finset.card_le_card hsub
    rw [if_pos hbend] at hdeg_b
    omega
  · -- b is not an endpoint: interior point, two p-neighbors plus c make three
    have hbX : b ≠ X.free := fun h => hbend (Or.inl h)
    have hbY : b ≠ Y.free := fun h => hbend (Or.inr h)
    have hi1pos : 0 < i1 := by
      by_contra h0
      push_neg at h0
      have hi10 : i1 = 0 := by omega
      rw [hi10, Walk.getVert_zero] at hi1eq
      exact hbX hi1eq.symm
    have hi1lt : i1 < p.length := by
      by_contra hlt
      push_neg at hlt
      have hle : i1 = p.length := by omega
      rw [hle, Walk.getVert_length] at hi1eq
      exact hbY hi1eq.symm
    have hcard : 3 ≤ (U X Y).degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({p.getVert (i1 - 1), p.getVert (i1 + 1), q.getVert (i0 - 1)} :
          Finset (Fin w)) ⊆ (U X Y).neighborFinset b := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [SimpleGraph.mem_neighborFinset]
        rcases ht with rfl | rfl | rfl
        · have h := p.adj_getVert_succ (i := i1 - 1) (by omega)
          rw [show i1 - 1 + 1 = i1 by omega, hi1eq] at h
          exact h.symm
        · have h := p.adj_getVert_succ (i := i1) (by omega)
          rw [hi1eq] at h
          exact h
        · exact hadjcb.symm
      have hne1 : p.getVert (i1 - 1) ≠ p.getVert (i1 + 1) := by
        intro hcontra
        have hinj := hp.getVert_injOn (show (i1 - 1 : ℕ) ∈ {i | i ≤ p.length} by
              show i1 - 1 ≤ p.length; omega)
            (show (i1 + 1 : ℕ) ∈ {i | i ≤ p.length} by show i1 + 1 ≤ p.length; omega)
            hcontra
        omega
      have hne2 : p.getVert (i1 - 1) ≠ q.getVert (i0 - 1) := by
        intro hcontra
        apply hprev
        rw [← hcontra]
        exact p.getVert_mem_support (i1 - 1)
      have hne3 : p.getVert (i1 + 1) ≠ q.getVert (i0 - 1) := by
        intro hcontra
        apply hprev
        rw [← hcontra]
        exact p.getVert_mem_support (i1 + 1)
      have hcard3 : ({p.getVert (i1 - 1), p.getVert (i1 + 1), q.getVert (i0 - 1)} :
          Finset (Fin w)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        exact ⟨hne1, hne2⟩
      rw [← hcard3]
      exact Finset.card_le_card hsub
    rw [if_neg hbend] at hdeg_b
    omega


/-! ## Forward walk `hamiltonian_walk` -/

/-- Iterating `finRotate` `m` times returns to the start (`m ≥ 1`). -/
theorem finRotate_iter_m (hm : 1 ≤ m) (a : Fin m) : (finRotate m)^[m] a = a := by
  have key : ∀ k : ℕ, ∀ b : Fin m, ((finRotate m)^[k] b).val = (b.val + k) % m := by
    intro k
    induction k with
    | zero => intro b; simp [Nat.mod_eq_of_lt b.isLt]
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      rw [show ((finRotate m)^[k] b) = ⟨(b.val + k) % m, Nat.mod_lt _ (by omega)⟩ from
        Fin.ext (ih b)]
      have hk1 : (finRotate m) ⟨(b.val + k) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨((b.val + k) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        rw [finRotate_apply, Fin.add_def]
        simp only [Fin.val_one']
        congr 1
        by_cases hm1 : m = 1
        · simp [hm1]
        · rw [Nat.mod_eq_of_lt (show 1 < m by omega)]
      rw [hk1]
      simp only [Fin.val_mk]
      rw [Nat.mod_add_mod]
      congr 1
  rw [Fin.ext_iff]
  rw [key]
  have hmod : (a.val + m) % m = a.val := by
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt a.isLt
  rw [hmod]

/-- Segment homomorphism for junction `j`: from `U (R j) (L j)` to `G` (`x ↦ Sum.inl (j, x)`). -/
def segHom {D : GlueData m w} (j : Fin m) : (U (D.R j) (D.L j)) →g (G D) where
  toFun x := Sum.inl (j, x)
  map_rel' {x y} h := by
    rw [u_adj] at h
    rw [g_adj_inl D]
    exact ⟨h.1, h.2⟩

/-- The segment walk maps to an `IsPath` in `G`, with support given by the homomorphism image. -/
theorem segHom_isPath {D : GlueData m w} (j : Fin m)
    {p : (U (D.R j) (D.L j)).Walk (D.L j).free (D.R j).free} (hp : p.IsPath) :
    (p.map (segHom (D := D) j)).IsPath ∧
      (p.map (segHom (D := D) j)).support = p.support.map (fun x => Sum.inl (j, x)) := by
  constructor
  · exact hp.map (f := segHom (D := D) j) (by
      intro a b hab
      exact congrArg Prod.snd (Sum.inl.inj hab))
  · simp [segHom, SimpleGraph.Walk.support_map]

/-- Half-edge pair walk: `(j, free (L j)) - inr j - (next j, free (R (next j)))`. -/
def halfWalk {D : GlueData m w} (j : Fin m) :
    (G D).Walk (Sum.inl (j, (D.L j).free)) (Sum.inl (finRotate m j, (D.R (finRotate m j)).free)) :=
  Walk.cons (G := G D) (by
    exact ((g_adj_inr D).mpr (Or.inl (by rw [D.thfreeL j]))).symm) (Walk.cons (G := G D) (by
    exact (g_adj_inr D).mpr (Or.inr (by rw [D.thfreeR j]))) Walk.nil)


/-- The value of `finRotate^[k] 0` is `k % m` (`m ≥ 1`). -/
theorem finRotate_iter_zero_val (hm : 1 ≤ m) (k : ℕ) :
    ((finRotate m)^[k] (⟨0, hm⟩ : Fin m)).val = k % m := by
  have key : ∀ k : ℕ, ∀ b : Fin m, ((finRotate m)^[k] b).val = (b.val + k) % m := by
    intro k
    induction k with
    | zero => intro b; simp [Nat.mod_eq_of_lt b.isLt]
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      rw [show ((finRotate m)^[k] b) = ⟨(b.val + k) % m, Nat.mod_lt _ (by omega)⟩ from
        Fin.ext (ih b)]
      have hk1 : (finRotate m) ⟨(b.val + k) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨((b.val + k) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        rw [finRotate_apply, Fin.add_def]
        simp only [Fin.val_one']
        congr 1
        by_cases hm1 : m = 1
        · simp [hm1]
        · rw [Nat.mod_eq_of_lt (show 1 < m by omega)]
      rw [hk1]
      simp only [Fin.val_mk]
      rw [Nat.mod_add_mod]
      congr 1
  rw [key]
  simp


/-- **Auxiliary lemma `hamiltonian_walk`** (forward direction): when all interfaces are `Good`, the covering paths of the junctions concatenate through the half-edge pairs into a Hamiltonian cycle of the whole graph. One step joins `halfWalk j` to the reversed segment `seg (next j)`; for `M = 1` a single step closes the cycle (both half-edge ends lie in the same junction), handled by the degenerate induction at `k = 0`. -/
theorem hamiltonian_walk {D : GlueData m w} (hm : 1 ≤ m) (hw : 3 ≤ w)
    (hgood : ∀ j, Good (D.R j) (D.L j)) : IsSingleCycle D := by
  classical
  have hseg : ∀ j : Fin m, ∃ p : (G D).Walk (Sum.inl (j, (D.L j).free)) (Sum.inl (j, (D.R j).free)),
      p.IsPath ∧ ∀ z : Fin w, Sum.inl (j, z) ∈ p.support ∧
        (∀ v, v ∈ p.support → ∃ z, v = Sum.inl (j, z)) := by
    intro j
    obtain ⟨p, hp⟩ := (hgood j).exists_isPath (D.R j).free (D.L j).free
    have hcov := seg_path_cover (hgood j) hw hp
    have hinj : Function.Injective (segHom (D := D) j) := by
      intro a b hab
      exact congrArg Prod.snd (Sum.inl.inj hab)
    have hpath : ((p.map (segHom (D := D) j)).reverse).IsPath :=
      (hp.map hinj).reverse
    have hsup : ((p.map (segHom (D := D) j)).reverse).support =
        p.support.reverse.map (fun x => Sum.inl (j, x)) := by
      rw [SimpleGraph.Walk.support_reverse]
      simp [segHom, SimpleGraph.Walk.support_map, List.map_reverse]
    refine ⟨(p.map (segHom (D := D) j)).reverse, hpath, fun z => ⟨?_, ?_⟩⟩
    · show Sum.inl (j, z) ∈ ((p.map (segHom (D := D) j)).reverse).support
      rw [hsup]
      exact List.mem_map.mpr ⟨z, List.mem_reverse.mpr (hcov z), rfl⟩
    · intro v hv
      have hv2 : v ∈ ((p.map (segHom (D := D) j)).reverse).support := hv
      rw [hsup] at hv2
      obtain ⟨z', _, rfl⟩ := List.mem_map.mp hv2
      exact ⟨z', rfl⟩
  choose seg hseg_path hseg_cov hseg_shape using hseg
  have hhalf_sup : ∀ j : Fin m, (halfWalk (D := D) j).support =
      [Sum.inl (j, (D.L j).free), Sum.inr j,
       Sum.inl (finRotate m j, (D.R (finRotate m j)).free)] := fun j => rfl
  have hseg_rev_shape : ∀ j : Fin m, ∀ v ∈ ((seg j).reverse).support,
      ∃ z, v = Sum.inl (j, z) := by
    intro j v hv
    rw [SimpleGraph.Walk.support_reverse] at hv
    rw [List.mem_reverse] at hv
    exact hseg_shape j ⟨0, by omega⟩ v hv
  have hseg_rev_cov : ∀ j : Fin m, ∀ z : Fin w,
      Sum.inl (j, z) ∈ ((seg j).reverse).support := by
    intro j z
    rw [SimpleGraph.Walk.support_reverse]
    exact List.mem_reverse.mpr (hseg_cov j z)
  have hseg_not_nil : ∀ j : Fin m, ¬ (seg j).Nil := by
    intro j hnil
    rw [SimpleGraph.Walk.nil_iff_length_eq] at hnil
    have hEq : (D.L j).free = (D.R j).free := by
      have h2 := SimpleGraph.Walk.getVert_length (seg j)
      rw [hnil, SimpleGraph.Walk.getVert_zero] at h2
      exact congrArg Prod.snd (Sum.inl.inj_iff.mp h2)
    exact (good_ne (show 2 ≤ w by omega) (hgood j)) hEq.symm
  have hhalf_path : ∀ j : Fin m, (halfWalk (D := D) j).IsPath := by
    intro j
    rw [SimpleGraph.Walk.isPath_def, hhalf_sup]
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.nodup_nil,
      and_true, not_or]
    refine ⟨⟨fun h => absurd h (by simp), fun h => ?_, by simp⟩,
      ⟨fun h => absurd h (by simp), by simp⟩, by simp⟩
    have e := Sum.inl.inj_iff.mp h
    have h1 : j = finRotate m j := congrArg Prod.fst e
    have h2 : (D.L j).free = (D.R (finRotate m j)).free := congrArg Prod.snd e
    have h3 : D.thL₀ j = D.thR₀ j := by
      rw [D.thfreeL j, D.thfreeR j]
      exact h2
    exact D.hthne j h3
  have hstart_not_tail : ∀ {a b : Fin m × Fin w ⊕ Fin m} {q : (G D).Walk a b},
      q.IsPath → a ∉ q.support.tail := by
    intro a b q hq
    have hnodup := hq.support_nodup
    have hcons := SimpleGraph.Walk.cons_tail_support q
    rw [← hcons] at hnodup
    exact (List.nodup_cons.mp hnodup).1
  -- One step (when next j ≠ j): IsPath property of halfWalk j joined with (seg (next j)).reverse
  have hstep_path : ∀ j : Fin m, finRotate m j ≠ j →
      ((halfWalk (D := D) j).append ((seg (finRotate m j)).reverse)).IsPath := by
    intro j hjne
    rw [(SimpleGraph.Walk.isPath_append (halfWalk (D := D) j) ((seg (finRotate m j)).reverse))]
    refine ⟨hhalf_path j, ((hseg_path (finRotate m j)).reverse).tail, ?_⟩
    intro v hv hv2
    rw [hhalf_sup] at hv
    simp only [List.mem_cons, List.mem_singleton] at hv
    have htail_mem : v ∈ ((seg (finRotate m j)).reverse).support :=
      List.mem_of_mem_tail hv2
    obtain ⟨z, rfl⟩ := hseg_rev_shape (finRotate m j) v htail_mem
    rcases hv with h | h | h
    · have e := Sum.inl.inj_iff.mp h
      have h1 : finRotate m j = j := congrArg Prod.fst e
      exact hjne h1
    · exact absurd h (by simp)
    · have hstart := hstart_not_tail (hseg_path (finRotate m j)).reverse
      rcases h with h | h
      · have h2 : z = (D.R (finRotate m j)).free :=
          congrArg Prod.snd (Sum.inl.inj h)
        subst h2
        exact hstart hv2
      · exact absurd h (by simp)
  have hchain : ∀ k : ℕ, k ≤ m - 1 → ∃ p : (G D).Walk
        (Sum.inl (⟨0, by omega⟩, (D.L ⟨0, by omega⟩).free))
        (Sum.inl ((finRotate m)^[k] ⟨0, by omega⟩,
          (D.L ((finRotate m)^[k] ⟨0, by omega⟩)).free)),
      p.IsPath ∧
      (∀ t : Fin m, 1 ≤ t.val ∧ t.val ≤ k → ∀ z : Fin w, Sum.inl (t, z) ∈ p.support) ∧
      (∀ t : Fin m, t.val < k → Sum.inr t ∈ p.support) ∧
      (∀ v, v ∈ p.support → v = Sum.inl (⟨0, by omega⟩, (D.L ⟨0, by omega⟩).free) ∨
        (∃ t z, 1 ≤ t.val ∧ t.val ≤ k ∧ v = Sum.inl (t, z)) ∨
        (∃ t, t.val < k ∧ v = Sum.inr t)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Walk.nil, SimpleGraph.Walk.IsPath.nil, fun t ht => by
        exfalso; omega, fun t ht => by exfalso; omega, ?_⟩
      intro v hv
      change v ∈ [_] at hv
      rw [List.mem_singleton] at hv
      exact Or.inl hv
    | succ k ih =>
      intro hk
      obtain ⟨pold, hp_path, hp_cov, hp_inr, hp_shape⟩ := ih (by omega)
      have haval : (((finRotate m)^[k] ⟨0, by omega⟩)).val = k := by
        have h1 := finRotate_iter_zero_val hm k
        have h2 : k % m = k := Nat.mod_eq_of_lt (by omega)
        omega
      have hnext : finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) =
          (finRotate m)^[k + 1] ⟨0, by omega⟩ := by
        rw [Function.iterate_succ_apply']
      have hnextval : (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩)).val = k + 1 := by
        rw [hnext]
        have h1 := finRotate_iter_zero_val hm (k + 1)
        have h2 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt (by omega)
        omega
      have hne : finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) ≠ ((finRotate m)^[k] ⟨0, by omega⟩) := by
        intro hcontra
        have := congrArg Fin.val hcontra
        rw [hnextval, haval] at this
        omega
      have hw_path : ((halfWalk (D := D) ((finRotate m)^[k] ⟨0, by omega⟩)).append
          ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse)).IsPath :=
        hstep_path ((finRotate m)^[k] ⟨0, by omega⟩) hne
      refine ⟨(pold.append ((halfWalk (D := D) ((finRotate m)^[k] ⟨0, by omega⟩)).append
          ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse))).copy
          rfl (by rw [hnext]), ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_copy]
        rw [(SimpleGraph.Walk.isPath_append pold _)]
        refine ⟨hp_path, hw_path.tail, ?_⟩
        intro v hv hv2
        have hv2' : v = Sum.inr ((finRotate m)^[k] ⟨0, by omega⟩) ∨
            v = Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩),
              (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free) ∨
            (∃ z, v = Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩), z) ∧
              v ∈ ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support.tail) := by
          rw [SimpleGraph.Walk.mem_tail_support_append_iff] at hv2
          rw [hhalf_sup] at hv2
          simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with h2 | h2
          · rcases h2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hmem : v ∈ ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support :=
              List.mem_of_mem_tail h2
            obtain ⟨z, rfl⟩ := hseg_rev_shape (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩)) v hmem
            exact Or.inr (Or.inr ⟨z, rfl, h2⟩)
        rcases hp_shape v hv with h0 | ⟨t, z, ht1, ht2, rfl⟩ | ⟨t, ht, rfl⟩
        · subst h0
          rcases hv2' with h2 | h2 | ⟨z, h2, _⟩
          · exact absurd h2 (by simp)
          · have e := Sum.inl.inj_iff.mp h2
            have h1 : (⟨0, by omega⟩ : Fin m) =
                finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) := congrArg Prod.fst e
            have h2v := congrArg Fin.val h1
            rw [hnextval] at h2v
            have h0v : ((⟨0, by omega⟩ : Fin m)).val = 0 := rfl
            omega
          · have e := Sum.inl.inj_iff.mp h2
            have h1 : (⟨0, by omega⟩ : Fin m) =
                finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) := congrArg Prod.fst e
            have h2v := congrArg Fin.val h1
            rw [hnextval] at h2v
            have h0v : ((⟨0, by omega⟩ : Fin m)).val = 0 := rfl
            omega
        · rcases hv2' with h2 | h2 | ⟨z2, h2, _⟩
          · exact absurd h2 (by simp)
          · have e := Sum.inl.inj_iff.mp h2
            have h1 : t = finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) :=
              congrArg Prod.fst e
            have h2v := congrArg Fin.val h1
            rw [hnextval] at h2v
            omega
          · have e := Sum.inl.inj_iff.mp h2
            have h1 : t = finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) :=
              congrArg Prod.fst e
            have h2v := congrArg Fin.val h1
            rw [hnextval] at h2v
            omega
        · rcases hv2' with h2 | h2 | ⟨z2, h2, _⟩
          · have e := Sum.inr.inj_iff.mp h2
            have hvval := congrArg Fin.val e
            rw [haval] at hvval
            omega
          · exact absurd h2 (by simp)
          · exact absurd h2 (by simp)
      · -- Covering segment 1..k+1
        intro t ht z
        rw [SimpleGraph.Walk.support_copy]
        rw [SimpleGraph.Walk.support_append]
        by_cases ht_old : t.val ≤ k
        · exact List.mem_append_left _ (hp_cov t ⟨ht.1, ht_old⟩ z)
        · have htv : t.val = k + 1 := by omega
          have ht_eq : t = finRotate m ((finRotate m)^[k] ⟨0, by omega⟩) := by
            apply Fin.ext
            rw [hnextval, htv]
          rw [ht_eq]
          exact List.mem_append_right _ (by
            have hmem := hseg_rev_cov (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩)) z
            have htel : (Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩), z) :
                  Fin m × Fin w ⊕ Fin m) ∈
                ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support.tail ∨
                (Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩), z) :
                  Fin m × Fin w ⊕ Fin m) =
                  Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩),
                    (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free) := by
              by_cases hz : z = (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free
              · exact Or.inr (by rw [hz])
              · left
                have hcons := SimpleGraph.Walk.cons_tail_support
                  ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse)
                have hnodup := ((hseg_path (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support_nodup
                rw [← hcons] at hnodup
                have hnot := (List.nodup_cons.mp hnodup).1
                have hmem2 : Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩), z) ∈
                    Sum.inl (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩),
                      (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free) ::
                      ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support.tail := by
                  rw [hcons]
                  exact hmem
                rw [List.mem_cons] at hmem2
                rcases hmem2 with hh | hh
                · have h2 : z = (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free :=
                    congrArg Prod.snd (Sum.inl.inj hh)
                  exact absurd h2 hz
                · exact hh
            rw [SimpleGraph.Walk.mem_tail_support_append_iff]
            rcases htel with htel | htel
            · exact Or.inr htel
            · exact Or.inl (by rw [htel, hhalf_sup]; simp))
      · -- inr covering
        intro t ht
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append]
        by_cases ht_old : t.val < k
        · exact List.mem_append_left _ (hp_inr t ht_old)
        · have htv : t.val = k := by omega
          have ht_eq : t = ((finRotate m)^[k] ⟨0, by omega⟩) := by
            apply Fin.ext
            rw [haval, htv]
          rw [ht_eq]
          exact List.mem_append_right _ (by
            rw [SimpleGraph.Walk.support_append]
            apply List.mem_append_left
            simp [halfWalk])
      · -- Shape
        intro v hv
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append] at hv
        rcases List.mem_append.mp hv with hv | hv
        · rcases hp_shape v hv with h0 | ⟨t, z, ht1, ht2, rfl⟩ | ⟨t, ht, rfl⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨t, z, ht1, by omega, rfl⟩)
          · exact Or.inr (Or.inr ⟨t, by omega, rfl⟩)
        · rw [SimpleGraph.Walk.support_append] at hv
          rcases List.mem_append.mp hv with hv | hv
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with h | h
            · subst h
              exact Or.inr (Or.inr ⟨((finRotate m)^[k] ⟨0, by omega⟩), by omega, rfl⟩)
            · subst h
              exact Or.inr (Or.inl ⟨finRotate m ((finRotate m)^[k] ⟨0, by omega⟩),
                (D.R (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).free, by omega, by omega, rfl⟩)
          · have hmem : v ∈ ((seg (finRotate m ((finRotate m)^[k] ⟨0, by omega⟩))).reverse).support :=
              List.mem_of_mem_tail hv
            obtain ⟨z, hz⟩ := hseg_rev_shape _ v hmem
            rw [hz]
            exact Or.inr (Or.inl ⟨finRotate m ((finRotate m)^[k] ⟨0, by omega⟩), z,
              by omega, by omega, rfl⟩)
  by_cases hm1 : m = 1
  · -- M = 1: one step closes the cycle, cycle = seg 0 joined with (halfWalk 0).reverse
    subst hm1
    refine ⟨Sum.inl (⟨0, hm⟩, (D.L ⟨0, hm⟩).free),
      (seg ⟨0, hm⟩).append ((halfWalk (D := D) ⟨0, hm⟩).reverse), ?_⟩
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨?_, ?_⟩
    · apply SimpleGraph.Walk.IsPath.isCycle_append (hseg_path ⟨0, hm⟩)
        ((hhalf_path ⟨0, hm⟩).reverse)
      · rw [List.disjoint_left]
        intro v hv hv2
        have hx1 : v ∈ (seg ⟨0, hm⟩).support := List.mem_of_mem_tail hv
        obtain ⟨z, hz⟩ := hseg_shape ⟨0, hm⟩ ⟨0, by omega⟩ v hx1
        change v ∈ [Sum.inr ⟨0, hm⟩, Sum.inl (⟨0, hm⟩, (D.L ⟨0, hm⟩).free)] at hv2
        simp only [List.mem_cons, List.mem_singleton] at hv2
        rcases hv2 with h | h
        · first
          | cases h.trans hz
          | cases h.symm.trans hz
        · rcases h with h | h
          · exact hstart_not_tail (hseg_path ⟨0, hm⟩) (h ▸ hv)
          · exact absurd h (by simp)
      · refine Or.inr ?_
        exact Nat.one_lt_two
    · intro v
      rw [SimpleGraph.Walk.support_append ((seg ⟨0, hm⟩)) ((halfWalk (D := D) ⟨0, hm⟩).reverse)]
      cases v with
      | inl tz =>
        obtain ⟨t, z⟩ := tz
        have ht0 : t = ⟨0, hm⟩ := Fin.ext (by have h := t.isLt; omega)
        subst ht0
        exact List.mem_append_left _ (hseg_cov ⟨0, hm⟩ z)
      | inr t =>
        have ht0 : t = ⟨0, hm⟩ := Fin.ext (by have h := t.isLt; omega)
        subst ht0
        refine List.mem_append_right _ ?_
        change (Sum.inr ⟨0, hm⟩ : Fin 1 × Fin w ⊕ Fin 1) ∈ [(Sum.inr ⟨0, hm⟩ : Fin 1 × Fin w ⊕ Fin 1), (Sum.inl (⟨0, hm⟩, (D.L ⟨0, hm⟩).free) : Fin 1 × Fin w ⊕ Fin 1)]
        simp
  · -- M ≥ 2: chain up to m-1, then close in one step
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp_path, hp_cov, hp_inr, hp_shape⟩ := hchain (m - 1) (le_refl _)
    have hval1 : (((finRotate m)^[m - 1] ⟨0, hm⟩)).val = m - 1 := by
      have h1 := finRotate_iter_zero_val hm (m - 1)
      have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    have hnext0 : finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩) = ⟨0, hm⟩ := by
      apply Fin.ext
      rw [finRotate_apply, Fin.add_def, hval1]
      simp only [Fin.val_one']
      rw [Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m from by omega,
        Nat.mod_self]
    have hne : finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩) ≠ ((finRotate m)^[m - 1] ⟨0, hm⟩) := by
      intro hcontra
      have hv1 := congrArg Fin.val hcontra
      rw [hval1] at hv1
      have hv2 : (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩)).val = 0 := by
        rw [hnext0]
      omega
    have hq_path : ((halfWalk (D := D) ((finRotate m)^[m - 1] ⟨0, hm⟩)).append
        (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl)).IsPath := by
      have hcopy : (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr ((hseg_path ⟨0, hm⟩).reverse)
      rw [(SimpleGraph.Walk.isPath_append (halfWalk (D := D) ((finRotate m)^[m - 1] ⟨0, hm⟩)) _)]
      refine ⟨hhalf_path ((finRotate m)^[m - 1] ⟨0, hm⟩), hcopy.tail, ?_⟩
      intro v hv hv2
      rw [hhalf_sup] at hv
      simp only [List.mem_cons, List.mem_singleton] at hv
      have htail_mem : v ∈ ((seg ⟨0, hm⟩).reverse).support := by
        have h2 : v ∈ (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).support :=
          List.mem_of_mem_tail hv2
        rwa [SimpleGraph.Walk.support_copy] at h2
      obtain ⟨z, rfl⟩ := hseg_rev_shape ⟨0, hm⟩ v htail_mem
      rcases hv with h | h | h
      · have e := Sum.inl.inj_iff.mp h
        have h1 : (⟨0, hm⟩ : Fin m) = ((finRotate m)^[m - 1] ⟨0, hm⟩) := congrArg Prod.fst e
        have h2v := congrArg Fin.val h1
        rw [hval1] at h2v
        omega
      · exact absurd h (by simp)
      · have hstart := hstart_not_tail ((hseg_path ⟨0, hm⟩).reverse)
        rcases h with h | h
        swap
        · exact absurd h (by simp)
        have h2 : z = (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free :=
          congrArg Prod.snd (Sum.inl.inj h)
        subst h2
        have hmem2 : Sum.inl (⟨0, hm⟩, (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free) ∈
            (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).support.tail := hv2
        rw [SimpleGraph.Walk.support_copy] at hmem2
        rw [hnext0] at hmem2
        exact hstart hmem2
    refine ⟨Sum.inl (⟨0, hm⟩, (D.L ⟨0, hm⟩).free),
      p.append ((halfWalk (D := D) ((finRotate m)^[m - 1] ⟨0, hm⟩)).append
        (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl)), ?_⟩
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨?_, ?_⟩
    · apply SimpleGraph.Walk.IsPath.isCycle_append hp_path hq_path
      · rw [List.disjoint_left]
        intro v hv hv2
        have hv_p : v ∈ p.support := List.mem_of_mem_tail hv
        rcases hp_shape v hv_p with h0 | ⟨t, z, ht1, ht2, rfl⟩ | ⟨t, ht, rfl⟩
        · -- v = start point; p.tail does not contain the start
          subst h0
          exact hstart_not_tail hp_path hv
        · -- v = inl (t, z) with 1 ≤ t.val ≤ m-1; compare with the shape of q.tail
          rw [SimpleGraph.Walk.mem_tail_support_append_iff] at hv2
          rw [hhalf_sup] at hv2
          simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with h2 | h2
          · rcases h2 with h2 | h2
            · exact absurd h2 (by simp)
            · have e := Sum.inl.inj_iff.mp h2
              have h1 : t = finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩) := congrArg Prod.fst e
              have h2v := congrArg Fin.val h1
              rw [hnext0] at h2v
              have h0v : ((⟨0, hm⟩ : Fin m)).val = 0 := rfl
              omega
          · have hmem2 : Sum.inl (t, z) ∈ ((seg ⟨0, hm⟩).reverse).support := by
              have h3 : Sum.inl (t, z) ∈
                  (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).support :=
                List.mem_of_mem_tail h2
              rwa [SimpleGraph.Walk.support_copy] at h3
            obtain ⟨z2, hz2⟩ := hseg_rev_shape ⟨0, hm⟩ _ hmem2
            have e := Sum.inl.inj_iff.mp hz2
            have h1 : t = ⟨0, hm⟩ := congrArg Prod.fst e
            have h2v := congrArg Fin.val h1
            rw [h1] at ht1
            have h0v : ((⟨0, hm⟩ : Fin m)).val = 0 := rfl
            omega
        · -- v = inr t with t.val < m-1; the inr point of q.tail is idx (val = m-1)
          rw [SimpleGraph.Walk.mem_tail_support_append_iff] at hv2
          have hv2' : (Sum.inr t : Fin m × Fin w ⊕ Fin m) = Sum.inr ((finRotate m)^[m - 1] ⟨0, hm⟩) ∨
              (Sum.inr t : Fin m × Fin w ⊕ Fin m) = Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩),
                (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free) ∨
              (∃ z, (Sum.inr t : Fin m × Fin w ⊕ Fin m) = Sum.inl ((⟨0, hm⟩ : Fin m), z)) := by
            rw [hhalf_sup] at hv2
            simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hv2
            rcases hv2 with h2 | h2
            · rcases h2 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Or.inl h2)
            · have hmem2 : Sum.inr t ∈ ((seg ⟨0, hm⟩).reverse).support := by
                have h3 : Sum.inr t ∈
                    (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).support :=
                  List.mem_of_mem_tail h2
                rwa [SimpleGraph.Walk.support_copy] at h3
              obtain ⟨z, hz⟩ := hseg_rev_shape ⟨0, hm⟩ _ hmem2
              exact Or.inr (Or.inr ⟨z, hz⟩)
          rcases hv2' with h2 | h2 | ⟨z, h2⟩
          · have e := Sum.inr.inj_iff.mp h2
            have h2v := congrArg Fin.val e
            rw [hval1] at h2v
            omega
          · exact absurd h2 (by simp)
          · exact absurd h2 (by simp)
      · refine Or.inr ?_
        rw [SimpleGraph.Walk.length_append]
        have h1 : (halfWalk (D := D) ((finRotate m)^[m - 1] ⟨0, hm⟩)).length = 2 := rfl
        have h2 : (0 : ℕ) < (((seg ⟨0, hm⟩).reverse).copy (u' := Sum.inl (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩), (D.R (finRotate m ((finRotate m)^[m - 1] ⟨0, hm⟩))).free)) (by rw [hnext0]) rfl).length := by
          rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse]
          have hnil := hseg_not_nil ⟨0, hm⟩
          rw [SimpleGraph.Walk.nil_iff_length_eq] at hnil
          omega
        omega
    · intro v
      rw [SimpleGraph.Walk.support_append]
      cases v with
      | inl tz =>
        obtain ⟨t, z⟩ := tz
        by_cases ht0 : t.val = 0
        · have ht_eq : t = ⟨0, hm⟩ := Fin.ext ht0
          subst ht_eq
          by_cases hz : z = (D.L ⟨0, hm⟩).free
          · subst hz
            refine List.mem_append_left _ ?_
            have hcons := SimpleGraph.Walk.cons_tail_support p
            rw [← hcons]
            exact List.mem_cons_self
          · by_cases hzr : z = (D.R ⟨0, hm⟩).free
            · subst hzr
              refine List.mem_append_right _ ?_
              rw [SimpleGraph.Walk.support_append]
              refine List.mem_append_left _ ?_
              simp only [halfWalk, SimpleGraph.Walk.support_cons,
                SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_singleton,
                List.not_mem_nil, or_false]
              rw [hnext0]
              exact Or.inr rfl
            · refine List.mem_append_right _ ?_
              rw [SimpleGraph.Walk.support_append]
              refine List.mem_append_right _ ?_
              rw [SimpleGraph.Walk.support_copy]
              have hmem : Sum.inl (⟨0, hm⟩, z) ∈ ((seg ⟨0, hm⟩).reverse).support :=
                hseg_rev_cov ⟨0, hm⟩ z
              have hcons := SimpleGraph.Walk.cons_tail_support ((seg ⟨0, hm⟩).reverse)
              have hnodup := ((hseg_path ⟨0, hm⟩).reverse).support_nodup
              rw [← hcons] at hnodup
              have hnot := (List.nodup_cons.mp hnodup).1
              have hmem2 : Sum.inl (⟨0, hm⟩, z) ∈
                  Sum.inl (⟨0, hm⟩, (D.R ⟨0, hm⟩).free) ::
                    ((seg ⟨0, hm⟩).reverse).support.tail := by
                rw [hcons]; exact hmem
              rw [List.mem_cons] at hmem2
              rcases hmem2 with hh | hh
              · have h2 : z = (D.R ⟨0, hm⟩).free :=
                  congrArg Prod.snd (Sum.inl.inj hh)
                exact absurd h2 hzr
              · exact hh
        · exact List.mem_append_left _ (hp_cov t ⟨by omega, by have h := t.isLt; omega⟩ z)
      | inr t =>
        by_cases htlt : t.val < m - 1
        · exact List.mem_append_left _ (hp_inr t htlt)
        · have htv : t.val = m - 1 := by have h := t.isLt; omega
          have ht_eq : t = ((finRotate m)^[m - 1] ⟨0, hm⟩) := Fin.ext (by rw [hval1, htv])
          subst ht_eq
          refine List.mem_append_right _ ?_
          rw [SimpleGraph.Walk.support_append]
          refine List.mem_append_left _ ?_
          simp [halfWalk]


/-- **Endpoint of a maximal path in a `U` component** (auxiliary lemma for the reverse direction of `glued_single_cycle_iff`): if the component `C` of `X.free` does not contain `Y.free`, then either `C = {X.free}`, or `C` contains a point `e` whose simple-graph degree in `U` is at most 1. Take a longest simple path `p` from a point `x0` of `C`, `x0 ≠ X.free`, to `X.free`: every neighbor of `x0` lies in the support of `p` (an outside neighbor would extend `p` by one edge, contradicting maximality), and an extra neighbor inside the support (other than `getVert 1`) would give an interior point three neighbors or `X.free` two neighbors, contradicting `u_degree_le_mdeg`; hence the degree is at most 1. -/
theorem u_component_max_degree {X Y : Pairing w} (hw : 3 ≤ w)
    (C : (U X Y).ConnectedComponent) (hC : X.free ∈ C.supp)
    (hY : Y.free ∉ C.supp) :
    (∀ x ∈ C.supp, x = X.free) ∨
    (∃ e ∈ C.supp, e ≠ X.free ∧ (U X Y).degree e ≤ 1) := by
  classical
  by_cases hsingle : ∀ x ∈ C.supp, x = X.free
  · exact Or.inl hsingle
  · push_neg at hsingle
    obtain ⟨x₀, hx₀, hx₀ne⟩ := hsingle
    have hx₀Y : x₀ ≠ Y.free := fun h => hY (h ▸ hx₀)
    have hreach : (U X Y).Reachable x₀ X.free :=
      (SimpleGraph.ConnectedComponent.eq).mp (by
        rw [show (U X Y).connectedComponentMk x₀ = C from
          (SimpleGraph.ConnectedComponent.mem_supp_iff C x₀).mp hx₀,
          show (U X Y).connectedComponentMk X.free = C from
          (SimpleGraph.ConnectedComponent.mem_supp_iff C X.free).mp hC])
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hqlen : q.length ≤ w := by
      have h1 := hq.length_lt (G := U X Y)
      rw [Fintype.card_fin] at h1
      omega
    set P : ℕ → Prop := fun n => ∃ a : Fin w, ∃ p : (U X Y).Walk a X.free, p.IsPath ∧ p.length = n with hP
    obtain ⟨a₀, p, hp_path, hp_len⟩ := Nat.findGreatest_spec hqlen (P := P) ⟨x₀, q, hq, rfl⟩
    have hpN_le : Nat.findGreatest P w ≤ w := Nat.findGreatest_le w
    have hPnew_le : ∀ n, P n → n ≤ p.length := by
      intro n hn
      have hle : n ≤ Nat.findGreatest P w := Nat.le_findGreatest (by
        obtain ⟨a', p', hp', hlen'⟩ := hn
        have h1 := hp'.length_lt (G := U X Y)
        rw [Fintype.card_fin] at h1
        omega) hn
      omega
    have hpN : Nat.findGreatest P w = p.length := hp_len.symm
    have hqpos : 0 < q.length := by
      by_contra h0
      push_neg at h0
      have hlen0 : q.length = 0 := by omega
      have h2 := SimpleGraph.Walk.getVert_length q
      rw [hlen0, SimpleGraph.Walk.getVert_zero] at h2
      exact hx₀ne h2
    have hp_eq_ge : q.length ≤ p.length := by
      have hle := Nat.le_findGreatest hqlen (P := P) ⟨x₀, q, hq, rfl⟩
      omega
    have hppos : 0 < p.length := by omega
    have ha₀C : a₀ ∈ C.supp := by
      have h1 : (U X Y).connectedComponentMk a₀ = C := by
        have h2 : (U X Y).connectedComponentMk X.free = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff C X.free).mp hC
        have h3 : (U X Y).Reachable a₀ X.free := ⟨p⟩
        rw [(SimpleGraph.ConnectedComponent.eq).mpr h3, h2]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C a₀).mpr h1
    have ha₀ne : a₀ ≠ X.free := by
      intro hcontra
      have h2 := SimpleGraph.Walk.getVert_length p
      have h3 := SimpleGraph.Walk.getVert_zero p
      have hinj := hp_path.getVert_injOn
        (show (0 : ℕ) ∈ {i | i ≤ p.length} by simp)
        (show (p.length : ℕ) ∈ {i | i ≤ p.length} by simp)
        (by rw [h3, h2, hcontra])
      omega
    -- claim: all neighbors of x0 lie in p.support
    have hclaim : ∀ c, (U X Y).Adj a₀ c → c ∈ p.support := by
      intro c hc
      by_contra hcnot
      have hnew_path : (hc.symm.toWalk.append p).IsPath := by
        rw [(SimpleGraph.Walk.isPath_append hc.symm.toWalk p)]
        refine ⟨?_, hp_path.tail, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def]
          have hlen : ((SimpleGraph.Adj.toWalk hc.symm).support.length) = 2 := rfl
          have hne : c ≠ a₀ := fun h => (U X Y).irrefl (h ▸ hc)
          simp [SimpleGraph.Adj.toWalk, hne]
        · rw [List.disjoint_left]
          intro v hv hv2
          have hsup1 : v = c ∨ v = a₀ := by
            have h2 : v ∈ [c, a₀] := hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
            rcases h2 with h2 | h2
            · exact Or.inl h2
            · exact Or.inr h2
          rcases hsup1 with rfl | rfl
          · exact hcnot (List.mem_of_mem_tail hv2)
          · have hnodup := hp_path.support_nodup
            have hcons := SimpleGraph.Walk.cons_tail_support p
            rw [← hcons] at hnodup
            exact (List.nodup_cons.mp hnodup).1 hv2
      have hlen_new : (hc.symm.toWalk.append p).length = p.length + 1 := by
        rw [SimpleGraph.Walk.length_append]
        have h1 : (SimpleGraph.Adj.toWalk hc.symm).length = 1 := rfl
        omega
      have hle := hPnew_le (p.length + 1) ⟨c, hc.symm.toWalk.append p, hnew_path, by rw [hlen_new]⟩
      omega
    -- the only possible neighbor of a0 is getVert 1
    have hdeg1 : (U X Y).degree a₀ ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (U X Y).neighborFinset a₀ ⊆ ({p.getVert 1} : Finset (Fin w)) := by
        intro c hc
        simp only [SimpleGraph.mem_neighborFinset] at hc
        have hcin : c ∈ p.support := hclaim c hc
        obtain ⟨i, hi_eq, hi_le⟩ := (SimpleGraph.Walk.mem_support_iff_exists_getVert).mp hcin
        simp only [Finset.mem_singleton]
        by_contra hcne
        have hi1 : i ≠ 1 := by
          intro h1
          apply hcne
          rw [← hi_eq, h1]
        have hi0 : i ≠ 0 := by
          intro h0
          rw [h0, SimpleGraph.Walk.getVert_zero] at hi_eq
          exact (U X Y).irrefl (hi_eq ▸ hc)
        have hdeg_c : (U X Y).degree c ≤ mdeg X Y c := u_degree_le_mdeg c
        have hfrees : X.free ≠ Y.free := by
          intro hfeq
          exact hY (hfeq ▸ hC)
        by_cases hiN : i = p.length
        · -- c = X.free: neighbors contain {getVert (N-1), a0} and mdeg X.free = 1
          have hcX : c = X.free := by
            rw [← hi_eq, hiN]
            exact SimpleGraph.Walk.getVert_length p
          have hNge2 : 2 ≤ p.length := by
            by_contra hlt
            push_neg at hlt
            have hN1 : p.length = 1 := by omega
            apply hi1
            omega
          have hcard : 2 ≤ (U X Y).degree c := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub2 : ({p.getVert (p.length - 1), a₀} : Finset (Fin w)) ⊆
                (U X Y).neighborFinset c := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [SimpleGraph.mem_neighborFinset]
              rcases ht with rfl | rfl
              · have hcN : c = p.getVert p.length :=
                  hcX.trans (SimpleGraph.Walk.getVert_length p).symm
                rw [hcN]
                have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
                rw [show p.length - 1 + 1 = p.length by omega] at h
                exact h.symm
              · exact hcX ▸ hc.symm
            have hne2 : p.getVert (p.length - 1) ≠ a₀ := by
              intro hcontra
              have hinj := hp_path.getVert_injOn
                (show (p.length - 1 : ℕ) ∈ {i | i ≤ p.length} by show p.length - 1 ≤ p.length; omega)
                (show (0 : ℕ) ∈ {i | i ≤ p.length} by simp)
                (by rw [SimpleGraph.Walk.getVert_zero]; exact hcontra)
              omega
            calc (2 : ℕ) = ({p.getVert (p.length - 1), a₀} : Finset (Fin w)).card := by
                    rw [Finset.card_pair hne2]
              _ ≤ ((U X Y).neighborFinset c).card := Finset.card_le_card hsub2
          have hmdegX : mdeg X Y c = 1 := by
            rw [mdeg_eq, hcX]
            simp [hfrees]
          omega
        · -- interior point: neighbors contain {getVert (i-1), getVert (i+1), a0} and mdeg c = 2
          have hi_lt : i < p.length := by omega
          have hcard : 3 ≤ (U X Y).degree c := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub2 : ({p.getVert (i - 1), p.getVert (i + 1), a₀} : Finset (Fin w)) ⊆
                (U X Y).neighborFinset c := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [SimpleGraph.mem_neighborFinset]
              rcases ht with rfl | rfl | rfl
              · have h := p.adj_getVert_succ (i := i - 1) (by omega)
                rw [show i - 1 + 1 = i by omega, hi_eq] at h
                exact h.symm
              · have h := p.adj_getVert_succ (i := i) (by omega)
                rw [hi_eq] at h
                exact h
              · exact hc.symm
            have hne1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
              intro hcontra
              have hinj := hp_path.getVert_injOn
                (show (i - 1 : ℕ) ∈ {i | i ≤ p.length} by show i - 1 ≤ p.length; omega)
                (show (i + 1 : ℕ) ∈ {i | i ≤ p.length} by show i + 1 ≤ p.length; omega)
                hcontra
              omega
            have hne2 : p.getVert (i - 1) ≠ a₀ := by
              intro hcontra
              have hinj := hp_path.getVert_injOn
                (show (i - 1 : ℕ) ∈ {i | i ≤ p.length} by show i - 1 ≤ p.length; omega)
                (show (0 : ℕ) ∈ {i | i ≤ p.length} by simp)
                (by rw [SimpleGraph.Walk.getVert_zero]; exact hcontra)
              omega
            have hne3 : p.getVert (i + 1) ≠ a₀ := by
              intro hcontra
              have hinj := hp_path.getVert_injOn
                (show (i + 1 : ℕ) ∈ {i | i ≤ p.length} by show i + 1 ≤ p.length; omega)
                (show (0 : ℕ) ∈ {i | i ≤ p.length} by simp)
                (by rw [SimpleGraph.Walk.getVert_zero]; exact hcontra)
              omega
            have hcard3 : ({p.getVert (i - 1), p.getVert (i + 1), a₀} :
                Finset (Fin w)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              push_neg
              exact ⟨hne1, hne2⟩
            rw [← hcard3]
            exact Finset.card_le_card hsub2
          have hmdeg_c : mdeg X Y c = 2 := by
            rw [mdeg_eq]
            have hcX' : c ≠ X.free := by
              intro hcontra
              have h2 : p.getVert i = p.getVert p.length := by
                rw [hi_eq, hcontra]
                exact (SimpleGraph.Walk.getVert_length p).symm
              have hinj := hp_path.getVert_injOn
                (show (i : ℕ) ∈ {i | i ≤ p.length} by omega)
                (show (p.length : ℕ) ∈ {i | i ≤ p.length} by simp) h2
              exact hiN (by omega)
            have hcY' : c ≠ Y.free := fun h => by
              have : Y.free ∈ C.supp := by
                rw [← h]
                exact (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hc).mp ha₀C
              exact hY this
            simp [hcX', hcY']
          omega
      calc ((U X Y).neighborFinset a₀).card ≤ ({p.getVert 1} : Finset (Fin w)).card :=
            Finset.card_le_card hsub
        _ = 1 := by simp
    exact Or.inr ⟨a₀, ha₀C, ha₀ne, hdeg1⟩

/-- **Confinement of walks in `G`** (auxiliary lemma for the reverse direction of `glued_single_cycle_iff`): the edge confinement guaranteed by `cycle_component_isolated` is preserved along the whole walk, provided the component contains neither free endpoint; confinement still forces the walk to stay in the component. -/
theorem walk_confinement {D : GlueData m w} (j : Fin m)
    (C : (U (D.R j) (D.L j)).ConnectedComponent)
    (hC : ∀ x, x ∈ C.supp → x ≠ (D.L j).free ∧ x ≠ (D.R j).free)
    {a b : Fin m × Fin w ⊕ Fin m} (q : (G D).Walk a b)
    {x : Fin w} (hx : x ∈ C.supp) (ha : a = Sum.inl (j, x)) :
    ∃ z, z ∈ C.supp ∧ b = Sum.inl (j, z) := by
  induction q generalizing x with
  | nil =>
    subst ha
    exact ⟨x, hx, rfl⟩
  | cons h q ih =>
    subst ha
    obtain ⟨y, hy, rfl⟩ := cycle_component_isolated j C hC hx h
    exact ih hy rfl


/-- **Main criterion `glued_single_cycle_iff`**: the glued graph is a single cycle iff all junction interfaces are connected (`∀ j, Good (R j) (L j)`). The cases `M = 1` and equal free points are handled in the same proof: forward by `hamiltonian_walk`; conversely, if some interface `U_j` is disconnected, take the component of an unreachable point `x`: if it contains `L.free` but not `R.free`, use `u_component_max_degree` to get a maximal endpoint of the `R.free` component (with `G` degree at most 1); otherwise the component avoids both free points and is isolated in `G` by `cycle_component_isolated` together with `walk_confinement`. -/
theorem glued_single_cycle_iff {D : GlueData m w} (hm : 1 ≤ m) (hw : 3 ≤ w) :
    (∀ j, Good (D.R j) (D.L j)) ↔ IsSingleCycle D := by
  classical
  constructor
  · exact hamiltonian_walk hm hw
  · intro hSC
    obtain ⟨hdeg, hpre⟩ := (isSingleCycle_iff (D := D) hm hw).mp hSC
    intro j
    by_contra hng
    -- hng : ¬ Good (R j) (L j), i.e. U_j is not Preconnected
    have hnotpre : ¬ (U (D.R j) (D.L j)).Preconnected := hng
    obtain ⟨x, hx⟩ : ∃ x, ¬ (U (D.R j) (D.L j)).Reachable x ((D.R j).free) := by
      by_contra hcon
      push_neg at hcon
      exact hnotpre (fun u v => (hcon u).trans (hcon v).symm)
    set C := (U (D.R j) (D.L j)).connectedComponentMk x with hCdef
    have hxC : x ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mpr rfl
    have hRC : (D.R j).free ∉ C.supp := by
      intro hmem
      apply hx
      exact (SimpleGraph.ConnectedComponent.eq).mp
        (((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hmem).symm)
    by_cases hL : (D.L j).free ∈ C.supp
    · -- Case B: the component of x contains L.free but not R.free; look at the R.free component C'
      set C' := (U (D.R j) (D.L j)).connectedComponentMk ((D.R j).free) with hC'def
      have hRC' : (D.R j).free ∈ C'.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C' _).mpr rfl
      have hLC' : (D.L j).free ∉ C'.supp := by
        intro hmem
        apply hRC
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C' _).mp hmem
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hL
        have h3 : (U (D.R j) (D.L j)).connectedComponentMk ((D.R j).free) =
            (U (D.R j) (D.L j)).connectedComponentMk x := h1.symm.trans h2
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr h3
      rcases u_component_max_degree hw C' hRC' hLC' with hsing | ⟨e, heC', heR, hedeg⟩
      · -- C' is the singleton {R.free}: σL(R.free) = R.free gives R.free = L.free, contradicting hRC
        have hσL : (D.L j).σ ((D.R j).free) = (D.R j).free := by
          by_contra hne
          have hadj := adj_wale_right (Y := D.L j) (X := D.R j) hne
          have hmem : (D.L j).σ ((D.R j).free) ∈ C'.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C' hadj).mp hRC'
          exact hne (hsing _ hmem)
        have heq : (D.R j).free = (D.L j).free := ((D.L j).hfixed _).mp hσL
        exact hRC (heq ▸ hL)
      · -- G degree of e at most 1: all G neighbors lie among the U neighbors in the same junction (e is not a free point, so no half-edge)
        have hsubG : (G D).neighborFinset (Sum.inl (j, e)) ⊆
            ((U (D.R j) (D.L j)).neighborFinset e).image
              (fun b : Fin w => (Sum.inl (j, b) : Fin m × Fin w ⊕ Fin m)) := by
          intro v hv
          simp only [SimpleGraph.mem_neighborFinset] at hv
          obtain hcase | hcase | ⟨j', ha, hb⟩ | ⟨j', ha, hb⟩ := g_adj_general hv
          · obtain ⟨j', e', y', ha, hb, hy⟩ := hcase
            have hj : j' = j := by
              have := congrArg Prod.fst (Sum.inl.inj_iff.mp ha)
              exact this.symm
            have hee : e = e' := congrArg Prod.snd (Sum.inl.inj_iff.mp ha)
            rw [← hee, hj] at hy
            rw [hj] at hb
            simp only [Finset.mem_image]
            refine ⟨y', ?_, hb.symm⟩
            rw [SimpleGraph.mem_neighborFinset]
            refine u_adj.mpr ⟨?_, hy⟩
            have heL : e ≠ (D.L j).free := fun h => hLC' (h ▸ heC')
            intro hh
            rcases hy with hy | hy
            · exact (D.R j).ne_self_of_ne_free heR (hy.symm.trans hh.symm)
            · exact (D.L j).ne_self_of_ne_free heL (hy.symm.trans hh.symm)
          · obtain ⟨j', ha, -⟩ := hcase
            exact absurd ha (by simp)
          · have hfree : e = (D.L j).free := by
              have e1 := Sum.inl.inj_iff.mp ha
              have h2 : e = D.thL₀ j' := congrArg Prod.snd e1
              rw [h2, D.thfreeL j']
              have h3 : j = j' := congrArg Prod.fst e1
              rw [h3]
            have hLC : (D.L j).free = e := hfree.symm
            have : (D.L j).free ∈ C'.supp := hLC ▸ heC'
            exact absurd this hLC'
          · have hfree : e = (D.R j).free := by
              have e1 := Sum.inl.inj_iff.mp ha
              have h2 : e = D.thR₀ j' := congrArg Prod.snd e1
              have h3 : j = finRotate m j' := congrArg Prod.fst e1
              rw [h2, D.thfreeR j', ← h3]
            exact absurd hfree heR
        have hcard : (G D).degree (Sum.inl (j, e)) ≤ 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have h1 : ((G D).neighborFinset (Sum.inl (j, e))).card ≤
              (((U (D.R j) (D.L j)).neighborFinset e).image
                (fun b : Fin w => (Sum.inl (j, b) : Fin m × Fin w ⊕ Fin m))).card :=
            Finset.card_le_card hsubG
          have h2 : (((U (D.R j) (D.L j)).neighborFinset e).image
                (fun b : Fin w => (Sum.inl (j, b) : Fin m × Fin w ⊕ Fin m))).card =
              ((U (D.R j) (D.L j)).neighborFinset e).card :=
            Finset.card_image_of_injective _ (fun a b hab =>
              congrArg Prod.snd (Sum.inl.inj hab))
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hedeg
          omega
        have h2 := hdeg (Sum.inl (j, e))
        omega
    · -- Cases A/C: the component of x avoids both free points; isolation plus G connectivity gives a contradiction
      have hC : ∀ y ∈ C.supp, y ≠ (D.L j).free ∧ y ≠ (D.R j).free := by
        intro y hy
        refine ⟨fun h => hL (h ▸ hy), fun h => hRC (h ▸ hy)⟩
      obtain ⟨q⟩ := hpre (Sum.inl (j, x)) (Sum.inl (j, (D.R j).free))
      obtain ⟨z, hzC, hz⟩ := walk_confinement j C hC q hxC rfl
      have hmem : (D.R j).free ∈ C.supp := by
        have e1 : Sum.inl (j, (D.R j).free) = Sum.inl (j, z) := hz
        have e2 : (D.R j).free = z := congrArg Prod.snd (Sum.inl.inj e1)
        rw [e2]
        exact hzC
      exact hRC hmem

#print axioms odd_degree_points
#print axioms cycle_component_isolated
#print axioms seg_path_cover
#print axioms isSingleCycle_iff
#print axioms hamiltonian_walk
#print axioms glued_single_cycle_iff

end ConjAW
