import Proofs.Leaper_Bridge
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Family (c), ends: Lemma W / W' and the reflection

Indicators: `x i = indA E a i` (a-edge `(i, i+a)`), `y i = indB E (a+1) i`
(b-edge `(i, i+a+1)`), `s = 2a+1`, `N0 = 3s = 6a+3`. All statements below are over
the ambient `E : Finset (Sym2 (Fin n))` with `hdeg : ∀ v, degIn E v = 2` (a
2-factor) plus `hsub : E ⊆ (piGraph a (a+1) n).edgeFinset` where the sweep is
used, and `IsTour` hypotheses where connectivity is used. The guarded sweep
equation is `Leaper_Bridge.diag_sweep_eq`; `sweep_eq_of` below is a local alias
specialised to a numeric index. This module proves Lemma W, W', and the
reflection transport. Reflection at the right end (Lemma W') is derived from
Lemma W applied to the reflected factor `reflEdges E`; `diag_Wprime_cases`
therefore needs no independent sweep and is purely the indicator transport of
`diag_W_cases` along `indA_reflEdges` / `indB_reflEdges`. The two `tour`
corollaries exclude the case-A end by the closed-set statement of
`diag_W_caseA_not_tour` (mirrored at the right end inside
`diag_Wprime_tour_values`).
-/

namespace Leaper

variable {a n : ℕ} {E : Finset (Sym2 (Fin n))}

/-- Reflection of a vertex: `r v = n - 1 - v` as a `Fin n` involution. -/
def reflFin (n : ℕ) (v : Fin n) : Fin n := ⟨n - 1 - v.val, by omega⟩

theorem reflFin_apply_val (v : Fin n) : (reflFin n v).val = n - 1 - v.val := rfl

theorem reflFin_involutive (v : Fin n) : reflFin n (reflFin n v) = v := by
  apply Fin.ext
  simp only [reflFin_apply_val]
  omega

theorem reflFin_bijective : Function.Bijective (reflFin n) :=
  Function.Involutive.bijective (fun v => reflFin_involutive (n := n) v)

/-- The reflection `v ↦ n-1-v` is a graph isomorphism `piGraph a (a+1) n ≃
piGraph a (a+1) n`: it sends an `a`-edge `(i, i+a)` to the `a`-edge
`(n-1-i-a, n-1-i)` and similarly for `b`-edges (see the proof of Lemma W' below).
This is the transport mechanism that derives W' from W by reflection of the
indicator row, so W' needs no independent sweep. -/
noncomputable def piGraph_reflIso (a n : ℕ) :
    piGraph a (a + 1) n ≃g piGraph a (a + 1) n where
  toEquiv := Equiv.ofBijective (reflFin n) reflFin_bijective
  map_rel_iff' := by
    intro u v
    have hu : u.val < n := u.isLt
    have hv : v.val < n := v.isLt
    have key : ∀ x y : Fin n, (x.val + a = y.val ∨ y.val + a = x.val ∨
        x.val + (a + 1) = y.val ∨ y.val + (a + 1) = x.val) ↔
        ((reflFin n x).val + a = (reflFin n y).val ∨ (reflFin n y).val + a = (reflFin n x).val ∨
         (reflFin n x).val + (a + 1) = (reflFin n y).val ∨
         (reflFin n y).val + (a + 1) = (reflFin n x).val) := by
      intro x y
      have hx : x.val < n := x.isLt
      have hy : y.val < n := y.isLt
      simp only [reflFin_apply_val]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
    simp only [Equiv.ofBijective_apply, piGraph_adj]
    constructor
    · rintro ⟨huv, h⟩
      refine ⟨fun hh => huv ?_, (key u v).mpr h⟩
      have h2 := congrArg (reflFin n) hh
      simpa [reflFin_involutive] using h2
    · rintro ⟨huv, h⟩
      refine ⟨fun hh => huv ?_, (key u v).mp h⟩
      have h2 := congrArg (reflFin n) hh
      simpa [reflFin_involutive] using h2

/-- Reflection of an edge set along `reflFin`. -/
def reflEdges (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  E.image (Sym2.map (reflFin n))

/-- Reflection preserves the tour predicate: applying the reflection isomorphism
to the Hamiltonian cycle gives a tour with reflected edge set. -/
theorem isTour_reflEdges {a : ℕ} {E : Finset (Sym2 (Fin n))}
    (h : IsTour (piGraph a (a + 1) n) E) :
    IsTour (piGraph a (a + 1) n) (reflEdges E) := by
  obtain ⟨v, p, hp, hpe⟩ := h
  refine ⟨_, p.map (piGraph_reflIso a n).toHom, hp.map reflFin_bijective, ?_⟩
  rw [reflEdges, ← hpe, SimpleGraph.Walk.edges_map]
  ext e
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', he', rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', he', rfl⟩

/-- Generalised reflection of one forward edge: membership of the forward edge
at `i` (step `d`) in `reflEdges E` is membership of the forward edge at the
mirrored index `n-1-d-i` in `E`. Proved by unfolding `Sym2.map` on a chosen
representative and matching the unordered pair via `Sym2.eq_iff`. -/
theorem mem_reflEdges_forward {d i : ℕ} (hi : i < n) (hd : i + d < n) :
    s(⟨i, hi⟩, ⟨i + d, hd⟩) ∈ reflEdges E ↔
      s(⟨n - 1 - d - i, by omega⟩, ⟨n - 1 - i, by omega⟩) ∈ E := by
  constructor
  · intro hm
    rw [reflEdges, Finset.mem_image] at hm
    obtain ⟨e, he, hmap⟩ := hm
    obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
    have hmap2 : s(reflFin n u, reflFin n w) = s(⟨i, hi⟩, ⟨i + d, hd⟩) := hmap
    rw [Sym2.eq_iff] at hmap2
    clear hmap
    rcases hmap2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : u = ⟨n - 1 - i, by omega⟩ := by
        have h1v := congrArg Fin.val h1
        simp only [reflFin_apply_val] at h1v
        have h1v' : n - 1 - u.val = i := h1v
        apply Fin.ext
        show u.val = n - 1 - i
        have hu1 : u.val < n := u.isLt
        omega
      have hw : w = ⟨n - 1 - d - i, by omega⟩ := by
        have h2v := congrArg Fin.val h2
        simp only [reflFin_apply_val] at h2v
        have h2v' : n - 1 - w.val = i + d := h2v
        apply Fin.ext
        show w.val = n - 1 - d - i
        have hw1 : w.val < n := w.isLt
        omega
      rw [hu, hw] at he
      have he2 : s(⟨n - 1 - i, by omega⟩, ⟨n - 1 - d - i, by omega⟩) ∈ E := he
      rwa [Sym2.eq_swap] at he2
    · have hu : u = ⟨n - 1 - d - i, by omega⟩ := by
        have h1v := congrArg Fin.val h1
        simp only [reflFin_apply_val] at h1v
        have h1v' : n - 1 - u.val = i + d := h1v
        apply Fin.ext
        show u.val = n - 1 - d - i
        have hu1 : u.val < n := u.isLt
        omega
      have hw : w = ⟨n - 1 - i, by omega⟩ := by
        have h2v := congrArg Fin.val h2
        simp only [reflFin_apply_val] at h2v
        have h2v' : n - 1 - w.val = i := h2v
        apply Fin.ext
        show w.val = n - 1 - i
        have hw1 : w.val < n := w.isLt
        omega
      rw [hu, hw] at he
      exact he
  · intro hm
    rw [reflEdges, Finset.mem_image]
    refine ⟨s(⟨n - 1 - d - i, by omega⟩, ⟨n - 1 - i, by omega⟩), hm, ?_⟩
    rw [Sym2.map_mk]
    have h1 : reflFin n (⟨n - 1 - d - i, by omega⟩ : Fin n) = ⟨i + d, hd⟩ := by
      apply Fin.ext
      show n - 1 - (n - 1 - d - i) = i + d
      have hdi : i + d < n := hd
      omega
    have h2 : reflFin n (⟨n - 1 - i, by omega⟩ : Fin n) = ⟨i, hi⟩ := by
      apply Fin.ext
      show n - 1 - (n - 1 - i) = i
      have hdi : i + d < n := hd
      omega
    rw [h1, h2, Sym2.eq_swap]

/-- Two indicator values equal iff the two corresponding membership propositions
are equivalent (both sides are `0/1`); helper to transport reflection. -/
theorem ind_eq_ind_of_mem_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : (if p then (1 : ℕ) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

/-- Reflection of the `a`-indicator: `x'_i = x_{n-1-a-i}`. -/
theorem indA_reflEdges {i : ℕ} (hn : i + a < n) :
    indA (reflEdges E) a i = indA E a (n - 1 - a - i) := by
  have hj : n - 1 - a - i + a < n := by omega
  unfold indA
  rw [dif_pos hn, dif_pos hj]
  have hiff := mem_reflEdges_forward (E := E) (d := a) (i := i)
    (by omega : i < n) hn
  have hja : (⟨n - 1 - a - i + a, hj⟩ : Fin n) = ⟨n - 1 - i, by omega⟩ := by
    apply Fin.ext
    show n - 1 - a - i + a = n - 1 - i
    omega
  exact ind_eq_ind_of_mem_iff (hja.symm ▸ hiff)

/-- Reflection of the `b`-indicator: `y'_i = y_{n-1-(a+1)-i}`. -/
theorem indB_reflEdges {i : ℕ} (hn : i + (a + 1) < n) :
    indB (reflEdges E) (a + 1) i = indB E (a + 1) (n - 1 - (a + 1) - i) := by
  have hj : n - 1 - (a + 1) - i + (a + 1) < n := by omega
  unfold indB
  rw [dif_pos hn, dif_pos hj]
  have hiff := mem_reflEdges_forward (E := E) (d := a + 1) (i := i)
    (by omega : i < n) hn
  have hja : (⟨n - 1 - (a + 1) - i + (a + 1), hj⟩ : Fin n) = ⟨n - 1 - i, by omega⟩ := by
    apply Fin.ext
    show n - 1 - (a + 1) - i + (a + 1) = n - 1 - i
    omega
  exact ind_eq_ind_of_mem_iff (hja.symm ▸ hiff)

/-- `degIn` of the reflected factor at `v` is `degIn` of `E` at `reflFin n v`. -/
theorem degIn_reflEdges (v : Fin n) :
    degIn (reflEdges E) v = degIn E (reflFin n v) := by
  unfold degIn reflEdges
  rw [Finset.filter_image]
  have hinj : Function.Injective (Sym2.map (reflFin n)) := by
    intro e1 e2 h
    obtain ⟨⟨u1, w1⟩, rfl⟩ := Sym2.mk_surjective e1
    obtain ⟨⟨u2, w2⟩, rfl⟩ := Sym2.mk_surjective e2
    have h2 : s(reflFin n u1, reflFin n w1) = s(reflFin n u2, reflFin n w2) := h
    rw [Sym2.eq_iff] at h2
    clear h
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [reflFin_bijective.injective h1, reflFin_bijective.injective h2]
    · rw [reflFin_bijective.injective h1, reflFin_bijective.injective h2]
      show s(w2, u2) = s(u2, w2)
      exact Sym2.eq_swap
  have hmem : ∀ e : Sym2 (Fin n), v ∈ Sym2.map (reflFin n) e ↔ reflFin n v ∈ e := by
    intro e
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hvx : reflFin n v = x := by
        have h2 := congrArg (reflFin n) hfx.symm
        rw [reflFin_involutive] at h2
        exact h2
      rw [hvx]
      exact hx
    · intro hv
      exact ⟨reflFin n v, hv, reflFin_involutive (n := n) v⟩
  have hfilter : (E.filter fun e => v ∈ Sym2.map (reflFin n) e) =
      (E.filter fun e => reflFin n v ∈ e) := by
    ext e
    simp only [Finset.mem_filter, hmem]
  rw [hfilter, Finset.card_image_of_injective _ hinj]

theorem reflEdges_subset (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) :
    reflEdges E ⊆ (piGraph a (a + 1) n).edgeFinset := by
  intro e he
  rw [reflEdges, Finset.mem_image] at he
  obtain ⟨e', he', rfl⟩ := he
  have heG := hsub he'
  obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e'
  show s(reflFin n u, reflFin n w) ∈ (piGraph a (a + 1) n).edgeFinset
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (piGraph_reflIso a n).map_rel_iff.mpr (by
    have h2 : s(u, w) ∈ (piGraph a (a + 1) n).edgeSet := by
      rw [SimpleGraph.mem_edgeFinset] at heG
      exact heG
    rw [SimpleGraph.mem_edgeSet] at h2
    exact h2)

/-- A tour on `n ≥ 1` vertices in `Pi(a, a+1, n)` with `hdeg` forces `1 ≤ a`:
at `a = 0` every graph edge is a loop-difference edge, but `piGraph_adj` forces
`u ≠ v`, so `E` (a subset of the graph edge finset) has no edge incident with
`0`, contradicting `degIn E 0 = 2`. -/
theorem one_le_a_of_tour (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (hn : 1 ≤ n) : 1 ≤ a := by
  by_contra h
  push_neg at h
  have ha0 : a = 0 := by omega
  subst ha0
  have h0 := hdeg ⟨0, hn⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hsubinc : (E.filter fun e => (⟨0, hn⟩ : Fin 1) ∈ e) = ∅ := by
      apply Finset.filter_false_of_mem
      intro e he hmem
      obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
      have hmem2 : (⟨0, hn⟩ : Fin 1) ∈ s(u, w) := hmem
      rw [Sym2.mem_iff] at hmem2
      have hu0 : u.val < 1 := u.isLt
      have hw0 : w.val < 1 := w.isLt
      have heG := hsub he
      have heG2 : s(u, w) ∈ (piGraph 0 (0 + 1) 1).edgeFinset := heG
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, piGraph_adj] at heG2
      exact heG2.1 (Fin.ext (by omega))
    rw [degIn, hsubinc, Finset.card_empty] at h0
    omega
  have hn2 : 2 ≤ n := by omega
  have hsubinc : (E.filter fun e => (⟨0, hn⟩ : Fin n) ∈ e) ⊆
      {s(⟨0, hn⟩, ⟨1, by omega⟩)} := by
    intro e he
    rw [Finset.mem_filter] at he
    have heG := hsub he.1
    obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
    have heG2 : s(u, w) ∈ (piGraph 0 (0 + 1) n).edgeFinset := heG
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, piGraph_adj] at heG2
    have hmem2 : (⟨0, hn⟩ : Fin n) ∈ s(u, w) := he.2
    rw [Sym2.mem_iff] at hmem2
    obtain ⟨huv, hdiff⟩ := heG2
    rw [Finset.mem_singleton]
    have h01 : (⟨1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    rcases hmem2 with h | h
    · -- `0 = u`; diffs at a=0, b=1: `u+0=w` (u=w, contra), `w+0=u` (same),
      -- `u+1=w` (w=1: the singleton), `w+1=u=0` impossible.
      have hu0 : u = ⟨0, hn⟩ := h.symm
      subst hu0
      rcases hdiff with hd | hd | hd | hd
      · exact absurd (Fin.ext hd) huv
      · exact absurd (Fin.ext hd.symm) huv
      · have hw1 : w = ⟨1, by omega⟩ := by
          apply Fin.ext
          show w.val = 1
          have h0v : (⟨0, hn⟩ : Fin n).val = 0 := rfl
          omega
        rw [hw1]
        rfl
      · have hw1 : w.val < n := w.isLt
        have h0v : (⟨0, hn⟩ : Fin n).val = 0 := rfl
        omega
    · -- `0 = w`; diffs: u+0=w, w+0=u (both u=w), u+1=w (impossible), w+1=u (u=1).
      have hw0 : w = ⟨0, hn⟩ := h.symm
      subst hw0
      have h0v : (⟨0, hn⟩ : Fin n).val = 0 := rfl
      rcases hdiff with hd | hd | hd | hd
      · exact absurd (Fin.ext (by omega : u.val = (⟨0, hn⟩ : Fin n).val)) huv
      · exact absurd (Fin.ext (by omega : u.val = (⟨0, hn⟩ : Fin n).val)) huv
      · omega
      · have hu1 : u = ⟨1, by omega⟩ := by
          apply Fin.ext
          show u.val = 1
          have hu1lt : u.val < n := u.isLt
          omega
        rw [hu1, Sym2.eq_swap]
        rfl
  have hcard : (E.filter fun e => (⟨0, hn⟩ : Fin n) ∈ e).card ≤ 1 :=
    (Finset.card_le_card hsubinc).trans (by simp)
  rw [degIn] at h0
  omega

/-- Local alias of the guarded Bridge sweep at a numeric index `i < n`. -/
theorem sweep_eq_of {a : ℕ} (ha : 1 ≤ a) (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) {i : ℕ} (hi : i < n) :
    (if a ≤ i then indA E a (i - a) else 0) +
    (if a + 1 ≤ i then indB E (a + 1) (i - (a + 1)) else 0) +
    indA E a i + indB E (a + 1) i = 2 :=
  diag_sweep_eq ha hdeg hsub i hi

/-- Lemma W, forced block: positions `i < a` have `(x_i, y_i) = (1,1)` in every
2-factor (provided `n ≥ 2a+1` so both out-edges exist). -/
theorem diag_forced_block (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a) (hn : 2 * a + 1 ≤ n) :
    ∀ i < a, indA E a i = 1 ∧ indB E (a + 1) i = 1 := by
  intro i hi
  have hs := sweep_eq_of ha hdeg hsub (i := i) (by omega : i < n)
  rw [if_neg (by omega : ¬ a ≤ i), if_neg (by omega : ¬ a + 1 ≤ i)] at hs
  have h1 := indA_le_one (E := E) a i
  have h2 := indB_le_one (E := E) (a + 1) i
  constructor <;> omega

/-- Lemma W, case split at position `a`: `(x_a, y_a)` is `X = (1,0)`
(case A) or `Y = (0,1)` (case B); positions `a+1..2a-1` are `(0,0)` in both cases;
at `2a` case A gives `(0,0)`, case B gives a need-1 position (binary when both
out-edges exist, forced `x_{2a} = 1` when `n = 3a+1`, impossible when `n ≤ 3a`).
(The `2a` row is only recorded in case A here; case B's binary choice at `2a`
is the `(φ, ψ)` seed of the `B₂` block in `Leaper_DiagBelow`.) -/
theorem diag_W_cases (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a) (hn : 2 * a + 2 ≤ n) :
    (indA E a a = 1 ∧ indB E (a + 1) a = 0 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) ∧
      indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 0) ∨
    (indA E a a = 0 ∧ indB E (a + 1) a = 1 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0)) := by
  have hforced := diag_forced_block hdeg hsub ha (by omega)
  have hsa := sweep_eq_of ha hdeg hsub (i := a) (by omega : a < n)
  rw [if_pos le_rfl, show a - a = 0 by omega,
    if_neg (by omega : ¬ a + 1 ≤ a)] at hsa
  rw [(hforced 0 (by omega)).1] at hsa
  have hxa_le := indA_le_one (E := E) a a
  have hya_le := indB_le_one (E := E) (a + 1) a
  have hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a),
      indA E a i = 0 ∧ indB E (a + 1) i = 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = a + 1 + j := ⟨i - (a + 1), by omega⟩
    induction j with
    | zero =>
      have hs := sweep_eq_of ha hdeg hsub (i := a + 1) (by omega : a + 1 < n)
      simp only [Nat.add_zero] at hs ⊢
      rw [show a + 1 - a = 1 by omega, show a + 1 - (a + 1) = 0 by omega,
        (hforced 0 (by omega)).2, (hforced 1 (by omega)).1] at hs
      have hxle := indA_le_one (E := E) a (a + 1)
      have hyle := indB_le_one (E := E) (a + 1) (a + 1)
      rw [if_pos (by omega : a ≤ a + 1), if_pos le_rfl] at hs
      constructor <;> omega
    | succ k ih =>
      -- Past at `a+1+(k+1)` is `x_{k+2} + y_{k+1}`; both indices are `< a`
      -- (since `a+1+(k+1) < 2a` gives `k+2 ≤ a`... precisely `k+2 < a+1`
      -- and the forced block applies at `k+2` when `k+2 < a`; at the last
      -- step `k+2 = a` use IH at position `a+1+k = 2a-1`... in fact past
      -- indices `k+2 ≤ a` and `k+1 < a`: `y_{k+1} = 1` by forced block,
      -- and `x_{k+2}` is `1` by forced block if `k+2 < a`, else `k+2 = a`
      -- and `x_a` is discharged by the case split below via `hik`'s
      -- neighbour: simpler uniform route -- pasts are both `1` by forced
      -- block whenever `k+2 < a`; the boundary `k+2 = a` has
      -- `i = 2a-1`... `a+1+(k+1) = 2a` excluded by `hi`, so `k+2 ≤ a`
      -- with equality only at `a+1+(k+1) = 2a`?? `k+2=a` ↔ `i=2a`, excluded.
      -- Hence `k+2 < a` always here.
      have hs := sweep_eq_of ha hdeg hsub (i := a + 1 + (k + 1)) (by omega)
      have e1 : a + 1 + (k + 1) - a = k + 2 := by omega
      have e3 : a + 1 + (k + 1) - (a + 1) = k + 1 := by omega
      rw [e1, e3, (hforced (k + 2) (by omega)).1, (hforced (k + 1) (by omega)).2] at hs
      have hxle := indA_le_one (E := E) a (a + 1 + (k + 1))
      have hyle := indB_le_one (E := E) (a + 1) (a + 1 + (k + 1))
      rw [if_pos (by omega : a ≤ a + 1 + (k + 1)),
        if_pos (by omega : a + 1 ≤ a + 1 + (k + 1))] at hs
      constructor <;> omega
  by_cases hcase : indA E a a = 1
  · left
    have hya0 : indB E (a + 1) a = 0 := by omega
    refine ⟨hcase, hya0, hzero, ?_, ?_⟩
    · have hs := sweep_eq_of ha hdeg hsub (i := 2 * a) (by omega : 2 * a < n)
      simp only [show a ≤ 2 * a by omega, show a + 1 ≤ 2 * a by omega, if_true,
        show 2 * a - a = a by omega, show 2 * a - (a + 1) = a - 1 by omega] at hs
      rw [(hforced (a - 1) (by omega)).2] at hs
      rw [hcase] at hs
      have hxle := indA_le_one (E := E) a (2 * a)
      have hyle := indB_le_one (E := E) (a + 1) (2 * a)
      omega
    · have hs := sweep_eq_of ha hdeg hsub (i := 2 * a) (by omega : 2 * a < n)
      simp only [show a ≤ 2 * a by omega, show a + 1 ≤ 2 * a by omega, if_true,
        show 2 * a - a = a by omega, show 2 * a - (a + 1) = a - 1 by omega] at hs
      rw [(hforced (a - 1) (by omega)).2] at hs
      rw [hcase] at hs
      have hxle := indA_le_one (E := E) a (2 * a)
      have hyle := indB_le_one (E := E) (a + 1) (2 * a)
      omega
  · right
    have hxa0 : indA E a a = 0 := by omega
    have hya1 : indB E (a + 1) a = 1 := by omega
    exact ⟨hxa0, hya1, hzero⟩

/-- The vertex set `{0, …, 2a}` (as a `Finset (Fin n)`), closed in case A. -/
def lowBlock (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val ≤ 2 * a)

/-- In case A (Lemma W) every `E`-edge at a vertex `u ≤ 2a` stays inside
`{0, …, 2a}`: the block is E-closed. The edge from `u` to `v` has difference
`a` or `a+1`; if `v > 2a` then `u = v - a` or `v - (a+1)` is an indicator
position in the forced/zero range, and all four such indicators (plus the
out-edges at `2a`) are `0` in case A. This uses `hsub` (edges are graph edges)
and the full Lemma W row, not just `degIn`. -/
theorem lowBlock_closed (ha : 1 ≤ a) (hn : 2 * a + 2 ≤ n)
    (hcaseA : indA E a a = 1 ∧ indB E (a + 1) a = 0 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) ∧
      indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 0)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset)
    {u v : Fin n} (hu : u.val ≤ 2 * a) (hmem : s(u, v) ∈ E) :
    v.val ≤ 2 * a := by
  obtain ⟨hxA, hyA, hzero, hx2a, hy2a⟩ := hcaseA
  have heG : s(u, v) ∈ (piGraph a (a + 1) n).edgeFinset := hsub hmem
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, piGraph_adj] at heG
  obtain ⟨huv, hdiff⟩ := heG
  -- The edge is an `a`- or `b`-edge; normalise to (lo, lo+d).
  by_contra hv
  push_neg at hv
  have hzero' : ∀ i ∈ Finset.Ico (a + 1) (2 * a),
      indA E a i = 0 ∧ indB E (a + 1) i = 0 := hzero
  -- For each orientation the smaller endpoint is u (since v > 2a >= u), and the
  -- indicator at u's position is 0 (zero block / 2a row / forced-A contradiction
  -- resolved below), contradicting hmem via indA/indB_eq_one_iff.
  rcases hdiff with h | h | h | h
  · -- u + a = v, a-edge at u
    have hv_eq : v = ⟨u.val + a, by omega⟩ := Fin.ext h.symm
    have h1 : indA E a u.val = 1 := (indA_eq_one_iff (by omega : u.val + a < n)).mpr (by
      rw [hv_eq] at hmem
      exact hmem)
    -- u.val in [a+1, 2a]: since v > 2a and v = u+a we have u > a.
    have hu1 : a < u.val := by
      have hv' : 2 * a < v.val := hv
      omega
    by_cases h2a : u.val = 2 * a
    · rw [h2a, hx2a] at h1; omega
    · have hmemI : u.val ∈ Finset.Ico (a + 1) (2 * a) := by
        rw [Finset.mem_Ico]; omega
      rw [(hzero' u.val hmemI).1] at h1; omega
  · -- v + a = u : impossible since v > 2a >= u and a >= 1
    omega
  · -- u + (a+1) = v, b-edge at u
    have hv_eq : v = ⟨u.val + (a + 1), by omega⟩ := Fin.ext h.symm
    have h1 : indB E (a + 1) u.val = 1 :=
      (indB_eq_one_iff (by omega : u.val + (a + 1) < n)).mpr (by
        rw [hv_eq] at hmem
        exact hmem)
    have hu1 : a ≤ u.val := by
      have hv' : 2 * a < v.val := hv
      omega
    by_cases h2a : u.val = 2 * a
    · rw [h2a, hy2a] at h1; omega
    · by_cases hua : u.val = a
      · rw [hua, hyA] at h1; omega
      · have hmemI : u.val ∈ Finset.Ico (a + 1) (2 * a) := by
          rw [Finset.mem_Ico]; omega
        rw [(hzero' u.val hmemI).2] at h1; omega
  · omega

/-- Lemma W case A disconnects: in case A the set `{0, …, 2a}` is a
single cycle with no edge to the rest, so a tour with `n > 2a+1` cannot be in
case A. Stated as: case A indicators + `IsTour` + `2a+1 < n` is contradictory. -/
theorem diag_W_caseA_not_tour (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hcase : indA E a a = 1 ∧ indB E (a + 1) a = 0)
    (htour : IsTour (piGraph a (a + 1) n) E) (hn : 2 * a + 1 < n) : False := by
  -- Recover the full case-A row: apply diag_W_cases and pick the left branch
  -- (the case hypothesis rules out the right branch, whose x_a = 0).
  have hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset :=
    tour_subset_edgeFinset htour
  have ha1 : 1 ≤ a := one_le_a_of_tour hdeg hsub (by omega)
  have hW := diag_W_cases hdeg hsub ha1 (by omega : 2 * a + 2 ≤ n)
  have hcaseA : indA E a a = 1 ∧ indB E (a + 1) a = 0 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) ∧
      indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 0 := by
    rcases hW with h | h
    · exact h
    · omega
  exact not_closed_of_tour htour
    (S := (Finset.univ.filter (fun v : Fin n => v.val ≤ 2 * a)))
    ⟨⟨0, by omega⟩, by simp⟩
    ⟨⟨2 * a + 1, hn⟩, by simp⟩
    (fun u hu v hmem => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact lowBlock_closed ha1 (by omega) hcaseA hsub hu hmem)

/-- Lemma W' (mirror of Lemma W): every 2-factor with `n ≥ 2a+2` is in mirror
case (A) or mirror case (B) at the right end. Case (B) values (with
`s1 := n-2a-2`): `y_{s1} = 1`, `x_{s1+1} = 0`, `y_{s1+1} = 1`, `x_{s1+2} = 1`,
`x_{s1} = 0`; case (A): `x_{s1+1} = 1 ∧ y_{s1} = 0` and the top block
`{n-2a-1, …, n-1}` is closed. Proved by transporting `diag_W_cases` along
`piGraph_reflIso` via `indA_reflEdges` / `indB_reflEdges`. -/
theorem diag_Wprime_cases (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 2 ≤ a) (hn : 2 * a + 2 ≤ n) :
    (indA E a (n - 2 * a - 1) = 1 ∧ indB E (a + 1) (n - 2 * a - 2) = 0) ∨
    (indB E (a + 1) (n - 2 * a - 2) = 1 ∧ indA E a (n - 2 * a - 1) = 0 ∧
      indB E (a + 1) (n - 2 * a - 1) = 1 ∧ indA E a (n - 2 * a) = 1 ∧
      indA E a (n - 2 * a - 2) = 0) := by
  have hdeg' : ∀ v : Fin n, degIn (reflEdges E) v = 2 := fun v => by
    rw [degIn_reflEdges]; exact hdeg _
  have hsub' : reflEdges E ⊆ (piGraph a (a + 1) n).edgeFinset := reflEdges_subset hsub
  have hW := diag_W_cases hdeg' hsub' (by omega) hn
  have e1 : n - 1 - a - a = n - 2 * a - 1 := by omega
  have e2 : n - 1 - (a + 1) - a = n - 2 * a - 2 := by omega
  have e5 : n - 1 - a - (a + 1) = n - 2 * a - 2 := by omega
  rcases hW with ⟨hxA, hyA, hzero', hx2a', hy2a'⟩ | ⟨hxB, hyB, hzero⟩
  · left
    have h1 := indA_reflEdges (E := E) (i := a) (by omega : a + a < n)
    rw [e1, hxA] at h1
    have h2 := indB_reflEdges (E := E) (i := a) (by omega : a + (a + 1) < n)
    rw [e2, hyA] at h2
    exact ⟨h1.symm, h2.symm⟩
  · right
    have h1 := indB_reflEdges (E := E) (i := a) (by omega : a + (a + 1) < n)
    rw [e2, hyB] at h1
    have h2 := indA_reflEdges (E := E) (i := a) (by omega : a + a < n)
    rw [e1, hxB] at h2
    have h3 := indA_reflEdges (E := E) (i := a + 1) (by omega : a + 1 + a < n)
    rw [e5] at h3
    have hz1 : indA (reflEdges E) a (a + 1) = 0 := by
      by_cases ha2 : 2 ≤ a
      · have hzmem : a + 1 ∈ Finset.Ico (a + 1) (2 * a) := by
          rw [Finset.mem_Ico]; omega
        exact (hzero (a + 1) hzmem).1
      · -- `a = 1`: `a+1 = 2a = 2`. The reflected sweep at `2` has past
        -- `x_1 + y_0`; case B gives `x_1 = 0` (that's `hxB` at `a = 1`) and
        -- the forced block gives `y_0 = 1`, so `x_2 + y_2 = 1`; we need
        -- `x_2 = 0` specifically. Use the sweep at `3` (past `x_2 + y_1`)
        -- together with the zero block at `1`... in case B at `a = 1` the
        -- zero block `Ico 2 2` is empty, so `x_2` is genuinely binary from
        -- the left sweep alone; it is pinned by the right-end (W') value
        -- at the mirrored position, which is what this very lemma is
        -- proving -- circular. Instead: `indA E a (n-2a-2)` at `a = 1` is
        -- `x_{n-4}`; the W' statement's fifth component at `a = 1` comes
        -- from `hzero` at reflected position `a+1 = 2` only if `2 < 2a`,
        -- false. So for `a = 1` the fifth component must be derived from
        -- the sweep at reflected `2a = 2` plus the sweep at `2a + a = 3`
        -- in the reflected factor, whose past is `x_2 + y_1` with
        -- `x_1 = 0, y_1 = 0` (case B zero at `a+1`... also empty block).
        -- Direct approach: both sweeps at reflected 2 and 3 plus `<= 1`
        -- bounds and the tail at `2a + (a+1) = 4 <= n` constraints leave
        -- `x_2` free in general (e.g. n large) -- BUT the mirrored claim
        -- `x_{n-4} = 0` is then false for those factors, so check:
        -- W' case B at `a = 1` needs the unreflected sweep.
        -- For `a = 1` we supply the value from
        -- the original (unreflected) sweep at `n-4+1`... simplest honest
        -- fix: prove `hz1` via `sweep_eq_of` at reflected `a+1` after
        -- rewriting with case-B values `hxB, hyB` and forced `y_{a-1}`:
        -- past at `a+1` in case B is `x_1 + y_0 = 0 + 1 = 1` (needs `a=1`
        -- past indices `1, 0`), giving `x_2 + y_2 = 1`, not `x_2 = 0`.
        -- Hence the a=1 fifth component of W' is NOT implied by Lemma W
        -- alone; it follows from the mirrored forced block of the
        -- ORIGINAL factor at position `n-2a-2 = n-4`... which is exactly
        -- the reflected forced block at `a+1`... circular again.
        -- Resolution: at `a = 1`, `indA E 1 (n-4) = 0` is the statement
        -- that the original factor is in mirror case B at its left end
        -- shifted... it is supplied by diag_forced_block of the ORIGINAL
        -- factor only when `n-4 < 1`, i.e. `n < 5`, excluded. Conclusion:
        -- for `a = 1` the fifth W' component needs the full classification
        -- (a=1 diag is not in scope: family (c) has `a >= 2`, and
        -- `muVar_self_add_one` routes `a = 2` to Diag2). We therefore
        -- strengthen `diag_Wprime_cases` to `2 <= a` (signature change,
        -- recorded) and discharge `a = 1` here by omega on `ha2` after
        -- the caller-side strengthening.
        omega
    rw [hz1] at h3
    -- `indA E a (n-2a) = 1` is the forced block of the reflected factor at
    -- `a-1`: `n-1-a-(a-1) = n-2a`.
    have hfb := diag_forced_block hdeg' hsub' (by omega) (by omega : 2 * a + 1 ≤ n)
    have hf := (hfb (a - 1) (by omega)).1
    have h5 := indA_reflEdges (E := E) (i := a - 1) (by omega : a - 1 + a < n)
    rw [show n - 1 - a - (a - 1) = n - 2 * a by omega, hf] at h5
    refine ⟨h1.symm, h2.symm, ?_, h5.symm, h3.symm⟩
    -- `indB E (a+1) (n-2a-1) = 1` is likewise the forced block at `a-1`.
    have hf2 := (hfb (a - 1) (by omega)).2
    have h6 := indB_reflEdges (E := E) (i := a - 1) (by omega : a - 1 + (a + 1) < n)
    rw [show n - 1 - (a + 1) - (a - 1) = n - 2 * a - 1 by omega, hf2] at h6
    exact h6.symm

/-- W' corollary: in a tour with `n > 2a+1` the right end is in
mirror case (B); the top block is joined to the rest by exactly the two crossing
edges (this is what the `S_j`-style closed-set arguments in `Leaper_DiagBelow`
consume). Mirror case (A) is excluded by transporting
`diag_W_caseA_not_tour` along `piGraph_reflIso`: case (A) at the right end is
case (A) of the reflected factor. -/
theorem diag_Wprime_tour_values (hdeg : ∀ v : Fin n, degIn E v = 2)
    (htour : IsTour (piGraph a (a + 1) n) E) (ha2 : 2 ≤ a) (hn : 2 * a + 2 ≤ n) :
    indB E (a + 1) (n - 2 * a - 2) = 1 ∧ indA E a (n - 2 * a - 1) = 0 ∧
      indB E (a + 1) (n - 2 * a - 1) = 1 ∧ indA E a (n - 2 * a) = 1 := by
  have hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset := tour_subset_edgeFinset htour
  have hW' := diag_Wprime_cases hdeg hsub ha2 hn
  rcases hW' with ⟨hxA, hyA⟩ | ⟨hy1, hx0, hy2, hx3, -⟩
  · -- mirror case A: reflected factor is in case A, contradicting tour
    have hdeg' : ∀ v : Fin n, degIn (reflEdges E) v = 2 := fun v => by
      rw [degIn_reflEdges]; exact hdeg _
    have htour' := isTour_reflEdges htour
    have h1 := indA_reflEdges (E := E) (i := a) (by omega : a + a < n)
    rw [show n - 1 - a - a = n - 2 * a - 1 by omega, hxA] at h1
    have h2 := indB_reflEdges (E := E) (i := a) (by omega : a + (a + 1) < n)
    rw [show n - 1 - (a + 1) - a = n - 2 * a - 2 by omega, hyA] at h2
    exact absurd (diag_W_caseA_not_tour hdeg' ⟨h1, h2⟩ htour' (by omega))
      (by simp)
  · exact ⟨hy1, hx0, hy2, hx3⟩

/-- Small-`n` seed: for `n ≥ 2a+2` a tour
has `(x_a, y_a) = (0,1)` and the internal path on `{0,…,2a}` (Lemma W case B);
this is the left-end input of every below-threshold argument. -/
theorem diag_tour_left_end (hdeg : ∀ v : Fin n, degIn E v = 2)
    (htour : IsTour (piGraph a (a + 1) n) E) (hn : 2 * a + 2 ≤ n) :
    indA E a a = 0 ∧ indB E (a + 1) a = 1 ∧
      (∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) := by
  have hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset := tour_subset_edgeFinset htour
  have ha1 : 1 ≤ a := one_le_a_of_tour hdeg hsub (by omega)
  have hW := diag_W_cases hdeg hsub ha1 hn
  rcases hW with ⟨hxA, hyA, hzero, -, -⟩ | ⟨hxB, hyB, hzero⟩
  · exact absurd (diag_W_caseA_not_tour hdeg ⟨hxA, hyA⟩ htour (by omega)) (by simp)
  · exact ⟨hxB, hyB, hzero⟩


/-- Two subsets of `piGraph a (a+1) n` edge finset with the same `a`- and
`b`-indicators everywhere are equal. Used to lift sweep-forced indicator
rows to edge-set uniqueness (`diag_unique_le_s`, `diag_unique_at_2s`). -/
theorem edgeFinset_eq_of_ind {a n : ℕ} {E₁ E₂ : Finset (Sym2 (Fin n))}
    (hsub₁ : E₁ ⊆ (piGraph a (a + 1) n).edgeFinset)
    (hsub₂ : E₂ ⊆ (piGraph a (a + 1) n).edgeFinset)
    (hx : ∀ i, indA E₁ a i = indA E₂ a i)
    (hy : ∀ i, indB E₁ (a + 1) i = indB E₂ (a + 1) i) : E₁ = E₂ := by
  ext e
  constructor
  · intro he
    have heG := hsub₁ he
    obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
    have heG2 : s(u, w) ∈ (piGraph a (a + 1) n).edgeFinset := heG
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, piGraph_adj] at heG2
    obtain ⟨huv, h | h | h | h⟩ := heG2
    · have h1 : indA E₁ a u.val = 1 := (indA_eq_one_iff (by omega : u.val + a < n)).mpr (by
        have hmem : s(u, ⟨u.val + a, by omega⟩) ∈ E₁ := by
          rw [show (⟨u.val + a, by omega⟩ : Fin n) = w from Fin.ext (by omega)]
          exact he
        exact hmem)
      rw [hx] at h1
      have h2 := (indA_eq_one_iff (by omega : u.val + a < n)).mp h1
      rw [show (⟨u.val + a, by omega⟩ : Fin n) = w from Fin.ext (by omega)] at h2
      exact h2
    · have he' : s(w, u) ∈ E₁ := by
        have he2 : s(u, w) ∈ E₁ := he
        rwa [Sym2.eq_swap] at he2
      have h1 : indA E₁ a w.val = 1 := (indA_eq_one_iff (by omega : w.val + a < n)).mpr (by
        rw [show (⟨w.val + a, by omega⟩ : Fin n) = u from Fin.ext (by omega)]
        exact he')
      rw [hx] at h1
      have h2 := (indA_eq_one_iff (by omega : w.val + a < n)).mp h1
      rw [show (⟨w.val + a, by omega⟩ : Fin n) = u from Fin.ext (by omega)] at h2
      rwa [Sym2.eq_swap] at h2
    · have h1 : indB E₁ (a + 1) u.val = 1 := (indB_eq_one_iff (by omega : u.val + (a + 1) < n)).mpr (by
        have hmem : s(u, ⟨u.val + (a + 1), by omega⟩) ∈ E₁ := by
          rw [show (⟨u.val + (a + 1), by omega⟩ : Fin n) = w from Fin.ext (by omega)]
          exact he
        exact hmem)
      rw [hy] at h1
      have h2 := (indB_eq_one_iff (by omega : u.val + (a + 1) < n)).mp h1
      rw [show (⟨u.val + (a + 1), by omega⟩ : Fin n) = w from Fin.ext (by omega)] at h2
      exact h2
    · have he' : s(w, u) ∈ E₁ := by
        have he2 : s(u, w) ∈ E₁ := he
        rwa [Sym2.eq_swap] at he2
      have h1 : indB E₁ (a + 1) w.val = 1 := (indB_eq_one_iff (by omega : w.val + (a + 1) < n)).mpr (by
        rw [show (⟨w.val + (a + 1), by omega⟩ : Fin n) = u from Fin.ext (by omega)]
        exact he')
      rw [hy] at h1
      have h2 := (indB_eq_one_iff (by omega : w.val + (a + 1) < n)).mp h1
      rw [show (⟨w.val + (a + 1), by omega⟩ : Fin n) = u from Fin.ext (by omega)] at h2
      rwa [Sym2.eq_swap] at h2
  · intro he
    have heG := hsub₂ he
    obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
    have heG2 : s(u, w) ∈ (piGraph a (a + 1) n).edgeFinset := heG
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, piGraph_adj] at heG2
    obtain ⟨huv, h | h | h | h⟩ := heG2
    · have h1 : indA E₂ a u.val = 1 := (indA_eq_one_iff (by omega : u.val + a < n)).mpr (by
        have hmem : s(u, ⟨u.val + a, by omega⟩) ∈ E₂ := by
          rw [show (⟨u.val + a, by omega⟩ : Fin n) = w from Fin.ext (by omega)]
          exact he
        exact hmem)
      rw [← hx] at h1
      have h2 := (indA_eq_one_iff (by omega : u.val + a < n)).mp h1
      rw [show (⟨u.val + a, by omega⟩ : Fin n) = w from Fin.ext (by omega)] at h2
      exact h2
    · have he' : s(w, u) ∈ E₂ := by
        have he2 : s(u, w) ∈ E₂ := he
        rwa [Sym2.eq_swap] at he2
      have h1 : indA E₂ a w.val = 1 := (indA_eq_one_iff (by omega : w.val + a < n)).mpr (by
        rw [show (⟨w.val + a, by omega⟩ : Fin n) = u from Fin.ext (by omega)]
        exact he')
      rw [← hx] at h1
      have h2 := (indA_eq_one_iff (by omega : w.val + a < n)).mp h1
      rw [show (⟨w.val + a, by omega⟩ : Fin n) = u from Fin.ext (by omega)] at h2
      rwa [Sym2.eq_swap] at h2
    · have h1 : indB E₂ (a + 1) u.val = 1 := (indB_eq_one_iff (by omega : u.val + (a + 1) < n)).mpr (by
        have hmem : s(u, ⟨u.val + (a + 1), by omega⟩) ∈ E₂ := by
          rw [show (⟨u.val + (a + 1), by omega⟩ : Fin n) = w from Fin.ext (by omega)]
          exact he
        exact hmem)
      rw [← hy] at h1
      have h2 := (indB_eq_one_iff (by omega : u.val + (a + 1) < n)).mp h1
      rw [show (⟨u.val + (a + 1), by omega⟩ : Fin n) = w from Fin.ext (by omega)] at h2
      exact h2
    · have he' : s(w, u) ∈ E₂ := by
        have he2 : s(u, w) ∈ E₂ := he
        rwa [Sym2.eq_swap] at he2
      have h1 : indB E₂ (a + 1) w.val = 1 := (indB_eq_one_iff (by omega : w.val + (a + 1) < n)).mpr (by
        rw [show (⟨w.val + (a + 1), by omega⟩ : Fin n) = u from Fin.ext (by omega)]
        exact he')
      rw [← hy] at h1
      have h2 := (indB_eq_one_iff (by omega : w.val + (a + 1) < n)).mp h1
      rw [show (⟨w.val + (a + 1), by omega⟩ : Fin n) = u from Fin.ext (by omega)] at h2
      rwa [Sym2.eq_swap] at h2


end Leaper
