import Proofs.Leaper_Defs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2

/-!
# Bridge: from a tour edge set to degree counts, closed sets, and indicator equations

A tour (`IsTour`) is used in two directions:

1. **Extraction.** From `IsTour G E` we read off: every vertex
   has exactly two incident edges in `E` (`degEqTwo`), no proper nonempty vertex set is
   `E`-closed (`not_closed_of_tour`, because the Hamiltonian cycle connects everything),
   and `E ⊆ G.edgeFinset`. This one-way bridge is all the lower-bound arguments need:
   to show `muVar ≥ N` it suffices to rule out two distinct tours below `N`.

2. **Forcing interface (proved here).**
   For the two families we introduce indicator functions
   - row `a = 1`: `xL i` = indicator of the long edge `(i, i+b)`, `xS i` = indicator of
     the short edge `(i, i+1)`;
   - diagonal `b = a+1`: `xA i` = indicator of the `a`-edge `(i, i+a)`, `xB i` =
     indicator of the `b`-edge `(i, i+b)`.
   The interface lemmas package the per-vertex degree equations (Lemma R1 / Lemma R)
   together with the 0/1 bounds. They are stated over all of `ℕ → ℕ` with out-of-range
   indices read as `0`, so the sweep arguments downstream can
   be pure `omega`/`induction` bookkeeping on indicators.

All indicator-valued lemmas take `hdeg : ∀ v : Fin n, degIn E v = 2` as hypothesis
rather than `IsTour`, so they apply verbatim to any 2-factor edge set, connected or not.
-/

namespace Leaper

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} {E : Finset (Sym2 (Fin n))}

instance decidableRel_piGraph_bridge (a b n : ℕ) : DecidableRel (piGraph a b n).Adj := fun u v =>
  decidable_of_iff' _ (piGraph_adj (a := a) (b := b) (n := n) (u := u) (v := v))

/-- The number of edges of `E` incident with `v` (counted with multiplicity one per
edge; `E` is a finset so each incident edge contributes 1). -/
def degIn (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (E.filter fun e => v ∈ e).card

/-- Symmetric membership helper: `s(u, v) ∈ E`, hiding the `Sym2` quotient order. -/
def inE (E : Finset (Sym2 (Fin n))) (u v : Fin n) : Prop := s(u, v) ∈ E

theorem inE_comm {u v : Fin n} : inE E u v ↔ inE E v u := by
  rw [inE, inE, Sym2.eq_swap]

theorem countP_incidence {α ι : Type*} [DecidableEq α] (l : List ι)
    (fst snd : ι → α) (hne : ∀ d ∈ l, fst d ≠ snd d) (v : α) :
    List.countP (fun d => (fst d = v) || (snd d = v)) l =
      List.countP (fun d => fst d = v) l + List.countP (fun d => snd d = v) l := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    have hd := hne d (by simp)
    have ht : ∀ x ∈ t, fst x ≠ snd x := fun x hx => hne x (List.mem_cons_of_mem d hx)
    have ih' := ih ht
    by_cases h1 : fst d = v
    · have h2 : snd d ≠ v := fun h => hd (h1.trans h.symm)
      have e1 : (fst d = v) = True := by simp [h1]
      have e2 : (snd d = v) = False := by simp [h2]
      simp only [List.countP_cons, decide_eq_true_eq, e1, e2]; simp [ih']; omega
    · by_cases h2 : snd d = v
      · have e1 : (fst d = v) = False := by simp [h1]
        have e2 : (snd d = v) = True := by simp [h2]
        simp only [List.countP_cons, decide_eq_true_eq, e1, e2]; simp [ih']; omega
      · have e1 : (fst d = v) = False := by simp [h1]
        have e2 : (snd d = v) = False := by simp [h2]
        simp only [List.countP_cons, decide_eq_true_eq, e1, e2]; simp [ih']

/-- Extraction: a tour edge set is 2-regular. The Hamiltonian cycle visits every
vertex ≠ start exactly once in its tail and the start twice; its dart list has `n`
distinct edges (`IsCycle` gives `IsTrail`), so each vertex sees exactly two of them. -/
theorem degEqTwo_of_tour (h : IsTour G E) : ∀ v : Fin n, degIn E v = 2 := by
  obtain ⟨s, p, hp, rfl⟩ := h
  intro v
  have hlen : p.length = n := by simpa using hp.length_eq
  have hcyc : p.IsCycle := hp.isCycle
  have h3 : 3 ≤ n := by rw [← hlen]; exact hcyc.isCircuit.three_le_length
  have hnodup : p.edges.Nodup := hcyc.isTrail.edges_nodup
  have hcard : degIn p.edges.toFinset v = (p.edges.filter fun e => v ∈ e).length := by
    unfold degIn
    rw [List.filter_toFinset]
    exact List.toFinset_card_of_nodup (hnodup.filter _)
  rw [hcard]
  have he : p.edges = p.darts.map Dart.edge := rfl
  rw [he, List.filter_map, List.length_map]
  have hpred : (p.darts.filter ((fun e => decide (v ∈ e)) ∘ Dart.edge)) =
      (p.darts.filter fun d => decide (d.fst = v) || decide (d.snd = v)) := by
    apply List.filter_congr
    intro d _
    simp only [Function.comp_apply]
    by_cases h1 : d.fst = v
    · have hm : v ∈ d.edge := by
        show v ∈ s(d.fst, d.snd)
        rw [Sym2.mem_iff]; exact Or.inl h1.symm
      simp [h1, hm]
    · by_cases h2 : d.snd = v
      · have hm : v ∈ d.edge := by
          show v ∈ s(d.fst, d.snd)
          rw [Sym2.mem_iff]; exact Or.inr h2.symm
        simp [h1, h2, hm]
      · have hm : v ∉ d.edge := by
          show v ∉ s(d.fst, d.snd)
          rw [Sym2.mem_iff]
          exact fun h => h.elim (fun h => h1 h.symm) (fun h => h2 h.symm)
        simp [h1, h2, hm]
  rw [hpred, ← List.countP_eq_length_filter,
    countP_incidence p.darts (fun d => d.fst) (fun d => d.snd) (fun d _ => d.fst_ne_snd) v]
  have hfstmap : p.darts.map (fun d => d.fst) ++ [s] = p.support := p.map_fst_darts_append
  have hsndmap : p.darts.map (fun d => d.snd) = p.support.tail := p.map_snd_darts
  have hfstcnt : List.countP (fun d => d.fst = v) p.darts = (p.darts.map fun d => d.fst).count v := by
    show List.countP (fun d => d.fst = v) p.darts = List.countP (fun x => x == v) (p.darts.map fun d => d.fst)
    rw [List.countP_map]
    apply List.countP_congr
    intro d _
    simp [beq_iff_eq]
  have hsndcnt : List.countP (fun d => d.snd = v) p.darts = (p.darts.map fun d => d.snd).count v := by
    show List.countP (fun d => d.snd = v) p.darts = List.countP (fun x => x == v) (p.darts.map fun d => d.snd)
    rw [List.countP_map]
    apply List.countP_congr
    intro d _
    simp [beq_iff_eq]
  rw [hfstcnt, hsndcnt]
  have hcs : p.support.count v = if v = s then 2 else 1 := by
    by_cases hvs : v = s
    · rw [if_pos hvs]; exact hvs ▸ hp.count_support_self
    · rw [if_neg hvs]; exact hp.support_count_of_ne (fun h => hvs h.symm)
  have htail : p.support.tail.count v = p.support.count v - (if v = s then 1 else 0) := by
    cases p with
    | nil => exfalso; exact hcyc.isCircuit.ne_nil rfl
    | cons h q =>
      simp only [Walk.support_cons, List.tail_cons, List.count_cons]
      by_cases hvs : v = s
      · subst hvs
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hb : (s == v) = false := beq_false_of_ne (fun h => hvs h.symm)
        simp [hb, hvs]
  have hfst2 : (p.darts.map fun d => d.fst).count v = 1 := by
    have h := congrArg (List.count v) hfstmap
    rw [List.count_append, List.count_singleton] at h
    by_cases hvs : v = s
    · subst hvs
      rw [hcs] at h
      simp only [beq_self_eq_true, ↓reduceIte] at h
      omega
    · have hbeq : (s == v) = false := beq_false_of_ne (fun h => hvs h.symm)
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
      rw [hcs] at h
      simp only [hvs, ↓reduceIte] at h
      omega
  rw [hfst2, hsndmap, htail, hcs]
  by_cases hvs : v = s <;> simp [hvs]

/-- Extraction: a tour edge set has no proper nonempty closed vertex set. If `S` were
closed under `E`-edges, the cycle walk could never leave `S`, contradicting that the
walk is Hamiltonian. -/
theorem not_closed_of_tour (h : IsTour G E) {S : Finset (Fin n)} (hne : S.Nonempty)
    (hproper : ∃ v, v ∉ S) (hS : ∀ u ∈ S, ∀ v, s(u, v) ∈ E → v ∈ S) : False := by
  obtain ⟨s, p, hp, rfl⟩ := h
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ := hproper
  -- Rotate the cycle to start at u ∈ S, then take the prefix walk u → w.
  have humem : u ∈ p.support := hp.mem_support u
  have hwmem : w ∈ (p.rotate u humem).support := by
    rw [Walk.mem_support_rotate_iff]; exact hp.mem_support w
  obtain ⟨d, hd, hfst, hsnd⟩ :=
    (p.rotate u humem |>.takeUntil w hwmem).exists_boundary_dart (↑S : Set (Fin n))
      (by simpa using hu) (by simpa using hw)
  -- d.edge lies in the takeUntil edges, hence in rotate edges, hence in p.edges.
  have hmem1 : d.edge ∈ ((p.rotate u humem).takeUntil w hwmem).edges :=
    Walk.edge_mem_edges_of_mem_darts hd
  have hmem2 : d.edge ∈ (p.rotate u humem).edges :=
    (p.rotate u humem).edges_takeUntil_subset_edges hwmem hmem1
  have hmem3 : d.edge ∈ p.edges :=
    (p.rotate_edges u humem).perm.subset hmem2
  have hmemE : d.edge ∈ p.edges.toFinset := List.mem_toFinset.mpr hmem3
  have hfstS : d.fst ∈ S := by simpa using hfst
  have hsndS : d.snd ∉ S := by simpa using hsnd
  apply hsndS
  have hmemE' : s(d.fst, d.snd) ∈ p.edges.toFinset := hmemE
  exact hS d.fst hfstS d.snd hmemE'

/-- A tour edge set only contains edges of the graph. -/
theorem tour_subset_edgeFinset [DecidableEq (Fin n)] [DecidableRel G.Adj] (h : IsTour G E) :
    E ⊆ G.edgeFinset := by
  letI : DecidableEq (Fin n) := instDecidableEqFin n
  obtain ⟨s, p, hp, rfl⟩ := h
  intro e he
  rw [SimpleGraph.mem_edgeFinset]
  exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)


/-- The indicator of the edge `(i, i+a)` in `E`, for `i : ℕ` (0 when out of range).
Defined via `Fin` coercion guards so the sweep proofs never unfold `Fin` arithmetic
inside degree equations. -/
noncomputable def indA (E : Finset (Sym2 (Fin n))) (a i : ℕ) : ℕ :=
  if h : i + a < n then (if s(⟨i, by omega⟩, ⟨i + a, h⟩) ∈ E then 1 else 0) else 0

/-- The indicator of the edge `(i, i+b)` in `E`. -/
noncomputable def indB (E : Finset (Sym2 (Fin n))) (b i : ℕ) : ℕ :=
  if h : i + b < n then (if s(⟨i, by omega⟩, ⟨i + b, h⟩) ∈ E then 1 else 0) else 0

theorem indA_le_one (a i : ℕ) : indA E a i ≤ 1 := by
  by_cases h : i + a < n
  · simp only [indA, h, ↓reduceDIte]
    split <;> simp
  · simp [indA, h]

theorem indB_le_one (b i : ℕ) : indB E b i ≤ 1 := by
  by_cases h : i + b < n
  · simp only [indB, h, ↓reduceDIte]
    split <;> simp
  · simp [indB, h]

/-- Support characterisation: `indA E a i = 1` iff the corresponding edge is in `E`. -/
theorem indA_eq_one_iff {a i : ℕ} (hn : i + a < n) :
    indA E a i = 1 ↔ s(⟨i, by omega⟩, ⟨i + a, hn⟩) ∈ E := by
  unfold indA
  rw [dif_pos hn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hh => by simp at hh, fun hh => absurd hh h⟩

/-- Support characterisation for `indB`. -/
theorem indB_eq_one_iff {b i : ℕ} (hn : i + b < n) :
    indB E b i = 1 ↔ s(⟨i, by omega⟩, ⟨i + b, hn⟩) ∈ E := by
  unfold indB
  rw [dif_pos hn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hh => by simp at hh, fun hh => absurd hh h⟩

/-- Past indicator conversion: `indA E p (v-p)` is the indicator of the past
edge `(v-p, v)` (the `+p` endpoint is `v` itself when `p ≤ v`). -/
theorem indA_past_eq {p v : ℕ} (hv : v < n) (hpv : p ≤ v) :
    indA E p (v - p) =
      (if s((⟨v - p, by omega⟩ : Fin n), (⟨v, hv⟩ : Fin n)) ∈ E then 1 else 0) := by
  unfold indA
  have h1 : v - p + p < n := by omega
  rw [dif_pos h1]
  have h2 : (⟨v - p + p, h1⟩ : Fin n) = (⟨v, hv⟩ : Fin n) :=
    Fin.ext (by show v - p + p = v; omega)
  rw [h2]

/-- Past indicator conversion for `indB`. -/
theorem indB_past_eq {q v : ℕ} (hv : v < n) (hqv : q ≤ v) :
    indB E q (v - q) =
      (if s((⟨v - q, by omega⟩ : Fin n), (⟨v, hv⟩ : Fin n)) ∈ E then 1 else 0) := by
  unfold indB
  have h1 : v - q + q < n := by omega
  rw [dif_pos h1]
  have h2 : (⟨v - q + q, h1⟩ : Fin n) = (⟨v, hv⟩ : Fin n) :=
    Fin.ext (by show v - q + q = v; omega)
  rw [h2]

/-- Future indicator conversion: `indA E p v` is the indicator of `(v, v+p)`
when `v + p < n`. -/
theorem indA_future_eq_of {p v : ℕ} (hv : v < n) (hpF : v + p < n) :
    indA E p v =
      (if s((⟨v, hv⟩ : Fin n), (⟨v + p, hpF⟩ : Fin n)) ∈ E then 1 else 0) := by
  unfold indA
  rw [dif_pos hpF]

/-- Future indicator conversion for `indB`. -/
theorem indB_future_eq_of {q v : ℕ} (hv : v < n) (hqF : v + q < n) :
    indB E q v =
      (if s((⟨v, hv⟩ : Fin n), (⟨v + q, hqF⟩ : Fin n)) ∈ E then 1 else 0) := by
  unfold indB
  rw [dif_pos hqF]

/-- Two Sym2 edges with distinct first-component values differ. -/
theorem sym2_ne_of_fst_ne {a b c d : Fin n} (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) :
    s(a, b) ≠ s(c, d) := by
  intro heq
  rw [Sym2.eq, Sym2.rel_iff'] at heq
  rcases heq with h | h
  · exact h1 (congrArg Fin.val (congrArg Prod.fst h))
  · exact h2 (congrArg Fin.val (congrArg Prod.fst h))

/-- Two candidate edges sharing no endpoint value differ. -/
theorem sym2_ne_of_vals {a b c d : Fin n}
    (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    s(a, b) ≠ s(c, d) := by
  intro heq
  rw [Sym2.eq, Sym2.rel_iff'] at heq
  rcases heq with h | h
  · exact h1 (congrArg Fin.val (congrArg Prod.fst h))
  · exact h2 (congrArg Fin.val (congrArg Prod.fst h))

/-- Symmetric membership: from a pair equation, `V ∈ s(x, V)`. -/
theorem mem_sym2_of_eq {V x : Fin n} (h : s(x, V) = s(x, V)) : V ∈ s(x, V) := by
  rw [Sym2.mem_iff]
  exact Or.inr rfl

/-- From `s(u, w) ∈ (piGraph p q n).edgeFinset`, read off adjacency. -/
theorem adj_of_mem_edgeFinset_piGraph {p q : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (piGraph p q n).edgeFinset) :
    ∃ u w : Fin n, e = s(u, w) ∧ (piGraph p q n).Adj u w := by
  obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
  refine ⟨u, w, rfl, ?_⟩
  rw [SimpleGraph.mem_edgeFinset] at he
  exact (SimpleGraph.mem_edgeSet (G := piGraph p q n) (v := u) (w := w)).mp he

/-- `s(u, w) ∈ (piGraph p q n).edgeFinset` gives the four addition equations. -/
theorem piGraph_diff_of_mem {p q : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (piGraph p q n).edgeFinset) :
    ∃ u w : Fin n, e = s(u, w) ∧
      (u.val + p = w.val ∨ w.val + p = u.val ∨ u.val + q = w.val ∨ w.val + q = u.val) := by
  obtain ⟨u, w, rfl, hadj⟩ := adj_of_mem_edgeFinset_piGraph he
  rw [piGraph_adj] at hadj
  exact ⟨u, w, rfl, hadj.2⟩

/-- Generic four-term sweep at vertex `v` for `Pi(p, q, n)`, `p ≠ q`, `p, q > 0`:
the incident edges of `v` are among the four candidates (past/future at steps
`p, q`), pairwise distinct, so `degIn` is the sum of the four indicators.
Past terms carry the guard `(if p ≤ v then … else 0)`; future terms are the
self-guarding `indA/indB` values at `v`. -/
theorem sweep_four {p q : ℕ} (hpq : p ≠ q) (hp0 : 0 < p) (hq0 : 0 < q)
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph p q n).edgeFinset) (v : ℕ) (hv : v < n) :
    (if p ≤ v then indA E p (v - p) else 0) +
      (if q ≤ v then indB E q (v - q) else 0) +
      indA E p v + indB E q v = 2 := by
  set V : Fin n := ⟨v, hv⟩ with hVdef
  set VpP : Fin n := ⟨v - p, by omega⟩ with hVpPdef
  set VqP : Fin n := ⟨v - q, by omega⟩ with hVqPdef
  have hinc : (E.filter fun e => V ∈ e).card = 2 := hdeg V
  set CpP : Finset (Sym2 (Fin n)) :=
    if h : p ≤ v then E.filter (fun e => e = s(VpP, V)) else ∅ with hCpP
  set CqP : Finset (Sym2 (Fin n)) :=
    if h : q ≤ v then E.filter (fun e => e = s(VqP, V)) else ∅ with hCqP
  set CfP : Finset (Sym2 (Fin n)) :=
    if h : v + p < n then E.filter (fun e => e = s(V, (⟨v + p, h⟩ : Fin n))) else ∅ with hCfP
  set CfQ : Finset (Sym2 (Fin n)) :=
    if h : v + q < n then E.filter (fun e => e = s(V, (⟨v + q, h⟩ : Fin n))) else ∅ with hCfQ
  have hpart : (E.filter fun e => V ∈ e) = CpP ∪ CqP ∪ CfP ∪ CfQ := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_filter] at he
      obtain ⟨u, w, heq, hd⟩ := piGraph_diff_of_mem (hsub he.1)
      have heE : s(u, w) ∈ E := heq ▸ he.1
      have hmem : V ∈ s(u, w) := heq ▸ he.2
      rw [Sym2.mem_iff] at hmem
      have hult : u.val < n := u.isLt
      have hwlt : w.val < n := w.isLt
      rcases hmem with hmem | hmem <;> rcases hd with hd | hd | hd | hd <;>
        simp only [Finset.mem_union]
      · -- V = u, u + p = w : future p
        have hu : u = V := hmem.symm
        have huval : u.val = v := congrArg Fin.val hu
        have hw : w = (⟨v + p, by omega⟩ : Fin n) :=
          Fin.ext (by show w.val = v + p; omega)
        refine Or.inl (Or.inr ?_)
        rw [hCfP, dif_pos (show v + p < n by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu hw⟩
      · -- V = u, w + p = u : past p (swapped)
        have hu : u = V := hmem.symm
        have huval : u.val = v := congrArg Fin.val hu
        have hw : w = (⟨v - p, by omega⟩ : Fin n) :=
          Fin.ext (by show w.val = v - p; omega)
        refine Or.inl (Or.inl (Or.inl ?_))
        rw [hCpP, dif_pos (show p ≤ v by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu hw).trans Sym2.eq_swap⟩
      · -- V = u, u + q = w : future q
        have hu : u = V := hmem.symm
        have huval : u.val = v := congrArg Fin.val hu
        have hw : w = (⟨v + q, by omega⟩ : Fin n) :=
          Fin.ext (by show w.val = v + q; omega)
        refine Or.inr ?_
        rw [hCfQ, dif_pos (show v + q < n by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu hw⟩
      · -- V = u, w + q = u : past q (swapped)
        have hu : u = V := hmem.symm
        have huval : u.val = v := congrArg Fin.val hu
        have hw : w = (⟨v - q, by omega⟩ : Fin n) :=
          Fin.ext (by show w.val = v - q; omega)
        refine Or.inl (Or.inl (Or.inr ?_))
        rw [hCqP, dif_pos (show q ≤ v by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu hw).trans Sym2.eq_swap⟩
      · -- V = w, u + p = w : past p
        have hw' : w = V := hmem.symm
        have hwval : w.val = v := congrArg Fin.val hw'
        have hu : u = (⟨v - p, by omega⟩ : Fin n) :=
          Fin.ext (by show u.val = v - p; omega)
        refine Or.inl (Or.inl (Or.inl ?_))
        rw [hCpP, dif_pos (show p ≤ v by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu hw'⟩
      · -- V = w, w + p = u : future p (swapped)
        have hw' : w = V := hmem.symm
        have hwval : w.val = v := congrArg Fin.val hw'
        have hu : u = (⟨v + p, by omega⟩ : Fin n) :=
          Fin.ext (by show u.val = v + p; omega)
        refine Or.inl (Or.inr ?_)
        rw [hCfP, dif_pos (show v + p < n by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu hw').trans Sym2.eq_swap⟩
      · -- V = w, u + q = w : past q
        have hw' : w = V := hmem.symm
        have hwval : w.val = v := congrArg Fin.val hw'
        have hu : u = (⟨v - q, by omega⟩ : Fin n) :=
          Fin.ext (by show u.val = v - q; omega)
        refine Or.inl (Or.inl (Or.inr ?_))
        rw [hCqP, dif_pos (show q ≤ v by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu hw'⟩
      · -- V = w, w + q = u : future q (swapped)
        have hw' : w = V := hmem.symm
        have hwval : w.val = v := congrArg Fin.val hw'
        have hu : u = (⟨v + q, by omega⟩ : Fin n) :=
          Fin.ext (by show u.val = v + q; omega)
        refine Or.inr ?_
        rw [hCfQ, dif_pos (show v + q < n by omega)]
        exact Finset.mem_filter.mpr ⟨heq ▸ heE, by rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu hw').trans Sym2.eq_swap⟩
    · intro he
      rw [Finset.mem_filter]
      simp only [Finset.mem_union] at he
      rcases he with ((he | he) | he) | he
      · by_cases hpv : p ≤ v
        · rw [hCpP, dif_pos hpv] at he
          rw [Finset.mem_filter] at he
          obtain ⟨heE, rfl⟩ := he
          exact ⟨heE, by rw [Sym2.mem_iff]; exact Or.inr rfl⟩
        · rw [hCpP, dif_neg hpv] at he; simp at he
      · by_cases hqv : q ≤ v
        · rw [hCqP, dif_pos hqv] at he
          rw [Finset.mem_filter] at he
          obtain ⟨heE, rfl⟩ := he
          exact ⟨heE, by rw [Sym2.mem_iff]; exact Or.inr rfl⟩
        · rw [hCqP, dif_neg hqv] at he; simp at he
      · by_cases hpF : v + p < n
        · rw [hCfP, dif_pos hpF] at he
          rw [Finset.mem_filter] at he
          obtain ⟨heE, rfl⟩ := he
          exact ⟨heE, by rw [Sym2.mem_iff]; exact Or.inl rfl⟩
        · rw [hCfP, dif_neg hpF] at he; simp at he
      · by_cases hqF : v + q < n
        · rw [hCfQ, dif_pos hqF] at he
          rw [Finset.mem_filter] at he
          obtain ⟨heE, rfl⟩ := he
          exact ⟨heE, by rw [Sym2.mem_iff]; exact Or.inl rfl⟩
        · rw [hCfQ, dif_neg hqF] at he; simp at he
  -- pairwise disjointness of the four candidate classes
  have hdisjPP_PQ : Disjoint CpP CqP := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hpv : p ≤ v <;> by_cases hqv : q ≤ v
    · rw [hCpP, dif_pos hpv] at he; rw [hCqP, dif_pos hqv] at hf
      rw [Finset.mem_filter] at he hf
      have heq : s((⟨v - p, by omega⟩ : Fin n), V) = s((⟨v - q, by omega⟩ : Fin n), V) := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCqP, dif_neg hqv] at hf; simp at hf
    · rw [hCpP, dif_neg hpv] at he; simp at he
    · rw [hCpP, dif_neg hpv] at he; simp at he
  have hdisjPP_FP : Disjoint CpP CfP := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hpv : p ≤ v <;> by_cases hpF : v + p < n
    · rw [hCpP, dif_pos hpv] at he; rw [hCfP, dif_pos hpF] at hf
      rw [Finset.mem_filter] at he hf
      have heq := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCfP, dif_neg hpF] at hf; simp at hf
    · rw [hCpP, dif_neg hpv] at he; simp at he
    · rw [hCpP, dif_neg hpv] at he; simp at he
  have hdisjPP_FQ : Disjoint CpP CfQ := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hpv : p ≤ v <;> by_cases hqF : v + q < n
    · rw [hCpP, dif_pos hpv] at he; rw [hCfQ, dif_pos hqF] at hf
      rw [Finset.mem_filter] at he hf
      have heq := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCfQ, dif_neg hqF] at hf; simp at hf
    · rw [hCpP, dif_neg hpv] at he; simp at he
    · rw [hCpP, dif_neg hpv] at he; simp at he
  have hdisjPQ_FP : Disjoint CqP CfP := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hqv : q ≤ v <;> by_cases hpF : v + p < n
    · rw [hCqP, dif_pos hqv] at he; rw [hCfP, dif_pos hpF] at hf
      rw [Finset.mem_filter] at he hf
      have heq := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCfP, dif_neg hpF] at hf; simp at hf
    · rw [hCqP, dif_neg hqv] at he; simp at he
    · rw [hCqP, dif_neg hqv] at he; simp at he
  have hdisjPQ_FQ : Disjoint CqP CfQ := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hqv : q ≤ v <;> by_cases hqF : v + q < n
    · rw [hCqP, dif_pos hqv] at he; rw [hCfQ, dif_pos hqF] at hf
      rw [Finset.mem_filter] at he hf
      have heq := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCfQ, dif_neg hqF] at hf; simp at hf
    · rw [hCqP, dif_neg hqv] at he; simp at he
    · rw [hCqP, dif_neg hqv] at he; simp at he
  have hdisjFP_FQ : Disjoint CfP CfQ := by
    rw [Finset.disjoint_left]
    intro e he hf
    by_cases hpF : v + p < n <;> by_cases hqF : v + q < n
    · rw [hCfP, dif_pos hpF] at he; rw [hCfQ, dif_pos hqF] at hf
      rw [Finset.mem_filter] at he hf
      have heq := he.2.symm.trans hf.2
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with h | h <;>
        have h1 := congrArg Fin.val (congrArg Prod.fst h) <;> have h2 := congrArg Fin.val (congrArg Prod.snd h) <;>
        simp [hVpPdef, hVqPdef, hVdef] at h1 h2 <;> omega
    · rw [hCfQ, dif_neg hqF] at hf; simp at hf
    · rw [hCfP, dif_neg hpF] at he; simp at he
    · rw [hCfP, dif_neg hpF] at he; simp at he
  have hdisj2 : Disjoint (CpP ∪ CqP) CfP := by
    rw [Finset.disjoint_left]
    intro e he hf
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact (Finset.disjoint_left.mp hdisjPP_FP he) hf
    · exact (Finset.disjoint_left.mp hdisjPQ_FP he) hf
  have hdisj3 : Disjoint (CpP ∪ CqP ∪ CfP) CfQ := by
    rw [Finset.disjoint_left]
    intro e he hf
    rw [Finset.mem_union] at he
    rcases he with he | he
    · rw [Finset.mem_union] at he
      rcases he with he | he
      · exact (Finset.disjoint_left.mp hdisjPP_FQ he) hf
      · exact (Finset.disjoint_left.mp hdisjPQ_FQ he) hf
    · exact (Finset.disjoint_left.mp hdisjFP_FQ he) hf
  have hcard : (E.filter fun e => V ∈ e).card =
      CpP.card + CqP.card + CfP.card + CfQ.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj3,
      Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisjPP_PQ]
  -- card of an equality-filter is the membership indicator
  have hfil_card : ∀ c : Sym2 (Fin n),
      (E.filter (fun e => e = c)).card = (if c ∈ E then 1 else 0) := by
    intro c
    have hfil : E.filter (fun e => e = c) = if c ∈ E then {c} else ∅ := by
      ext e
      by_cases he : c ∈ E
      · rw [if_pos he]
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact he, h⟩⟩
      · rw [if_neg he]
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        subst h2
        exact he h1
    rw [hfil]
    split_ifs <;> simp
  have hcardPP : CpP.card = (if p ≤ v then indA E p (v - p) else 0) := by
    by_cases hpv : p ≤ v
    · rw [hCpP, dif_pos hpv, hfil_card, if_pos hpv, indA_past_eq hv hpv]
    · rw [hCpP, dif_neg hpv, Finset.card_empty, if_neg hpv]
  have hcardPQ : CqP.card = (if q ≤ v then indB E q (v - q) else 0) := by
    by_cases hqv : q ≤ v
    · rw [hCqP, dif_pos hqv, hfil_card, if_pos hqv, indB_past_eq hv hqv]
    · rw [hCqP, dif_neg hqv, Finset.card_empty, if_neg hqv]
  have hcardFP : CfP.card = indA E p v := by
    by_cases hpF : v + p < n
    · rw [hCfP, dif_pos hpF, hfil_card, indA_future_eq_of hv hpF]
    · have hz : indA E p v = 0 := by
        unfold indA
        rw [dif_neg hpF]
      rw [hCfP, dif_neg hpF, Finset.card_empty, hz]
  have hcardFQ : CfQ.card = indB E q v := by
    by_cases hqF : v + q < n
    · rw [hCfQ, dif_pos hqF, hfil_card, indB_future_eq_of hv hqF]
    · have hz : indB E q v = 0 := by
        unfold indB
        rw [dif_neg hqF]
      rw [hCfQ, dif_neg hqF, Finset.card_empty, hz]
  rw [← hcardPP, ← hcardPQ, ← hcardFP, ← hcardFQ, ← hcard]
  exact hinc

/-- Diagonal sweep, degree form (Lemma R of the accompanying note):
at every vertex `v < n`, `x_{v-a} + y_{v-b} + x_v + y_v = 2` with the past terms
guarded by `a ≤ v` resp. `a+1 ≤ v`. -/
theorem diag_sweep_eq {a : ℕ} (ha : 1 ≤ a) (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) :
    ∀ v < n, (if a ≤ v then indA E a (v - a) else 0) +
      (if a + 1 ≤ v then indB E (a + 1) (v - (a + 1)) else 0) +
      indA E a v + indB E (a + 1) v = 2 := by
  intro v hv
  exact sweep_four (p := a) (q := a + 1) (by omega) ha (by omega) hdeg hsub v hv

/-- Degenerate steps `b ≤ 1` admit no 2-factor of `Pi(1, b, n)`: vertex `0`
has at most one incident edge (the other endpoint must have value `1`). -/
theorem row1_degenerate_contra {b : ℕ} (hb : b ≤ 1)
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph 1 b n).edgeFinset) (hn : 0 < n) : False := by
  have h0 := hdeg ⟨0, hn⟩
  rw [degIn] at h0
  by_cases hn1 : n = 1
  · subst hn1
    have hempty : (E.filter fun e => (⟨0, hn⟩ : Fin 1) ∈ e) = ∅ := by
      apply Finset.filter_false_of_mem
      intro e he hmem
      obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective e
      have heG := hsub he
      have ⟨u', w', heq', hadj'⟩ := adj_of_mem_edgeFinset_piGraph heG
      rw [piGraph_adj] at hadj'
      have h1eq : s(u, w) = s(u', w') := heq'
      have hu0 : u.val < 1 := u.isLt
      have hw0 : w.val < 1 := w.isLt
      exact hadj'.1 (by rw [Sym2.eq, Sym2.rel_iff'] at h1eq; rcases h1eq with h | h <;> exact Fin.ext (by have := congrArg Prod.fst h; simp at this; omega))
    rw [hempty, Finset.card_empty] at h0
    omega
  · have hn2 : 2 ≤ n := by omega
    have hsubinc : (E.filter fun e => (⟨0, hn⟩ : Fin n) ∈ e) ⊆
        {s(⟨0, hn⟩, ⟨1, by omega⟩)} := by
      intro e he
      rw [Finset.mem_filter] at he
      have heG := hsub he.1
      obtain ⟨u, w, heq, hadj⟩ := adj_of_mem_edgeFinset_piGraph heG
      rw [piGraph_adj] at hadj
      have hmem : (⟨0, hn⟩ : Fin n) ∈ e := he.2
      rw [heq, Sym2.mem_iff] at hmem
      have hult : u.val < n := u.isLt
      have hwlt : w.val < n := w.isLt
      have hb0 : b ≤ 1 := hb
      have hne : u.val ≠ w.val := fun h => hadj.1 (Fin.ext h)
      rcases hmem with hmem | hmem <;> rcases hadj.2 with hd | hd | hd | hd
      all_goals rw [Finset.mem_singleton]
      -- mem V = u (hmem : ⟨0,hn⟩ = u), 4 diffs:
      · have hu0 : u = (⟨0, hn⟩ : Fin n) := hmem.symm
        have huv : u.val = 0 := congrArg Fin.val hu0
        have hw1 : w = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show w.val = 1; omega
        rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu0 hw1
      · have hu0 : u = (⟨0, hn⟩ : Fin n) := hmem.symm
        have huv : u.val = 0 := congrArg Fin.val hu0
        have hw1 : w = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show w.val = 1; omega
        rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu0 hw1
      · have hu0 : u = (⟨0, hn⟩ : Fin n) := hmem.symm
        have huv : u.val = 0 := congrArg Fin.val hu0
        have hw1 : w = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show w.val = 1; omega
        rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu0 hw1
      · have hu0 : u = (⟨0, hn⟩ : Fin n) := hmem.symm
        have huv : u.val = 0 := congrArg Fin.val hu0
        have hw1 : w = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show w.val = 1; omega
        rw [heq]; exact congrArg₂ (fun a b => s(a, b)) hu0 hw1
      -- mem V = w (hmem : ⟨0,hn⟩ = w), 4 diffs:
      · have hw0 : w = (⟨0, hn⟩ : Fin n) := hmem.symm
        have hww : w.val = 0 := congrArg Fin.val hw0
        have hu1 : u = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show u.val = 1; omega
        rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu1 hw0).trans Sym2.eq_swap
      · have hw0 : w = (⟨0, hn⟩ : Fin n) := hmem.symm
        have hww : w.val = 0 := congrArg Fin.val hw0
        have hu1 : u = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show u.val = 1; omega
        rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu1 hw0).trans Sym2.eq_swap
      · have hw0 : w = (⟨0, hn⟩ : Fin n) := hmem.symm
        have hww : w.val = 0 := congrArg Fin.val hw0
        have hu1 : u = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show u.val = 1; omega
        rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu1 hw0).trans Sym2.eq_swap
      · have hw0 : w = (⟨0, hn⟩ : Fin n) := hmem.symm
        have hww : w.val = 0 := congrArg Fin.val hw0
        have hu1 : u = (⟨1, by omega⟩ : Fin n) := by
          apply Fin.ext; show u.val = 1; omega
        rw [heq]; exact (congrArg₂ (fun a b => s(a, b)) hu1 hw0).trans Sym2.eq_swap
    have hcard : (E.filter fun e => (⟨0, hn⟩ : Fin n) ∈ e).card ≤ 1 :=
      (Finset.card_le_card hsubinc).trans (by simp)
    omega

/-- Row `a = 1` sweep, degree form (Lemma R1 of the accompanying note):
with `x i` the long-edge indicator `(i, i+b)` and `y i` the short-edge indicator
`(i, i+1)`, every vertex `v < n` satisfies
`y_{v-1} + y_v + x_v + x_{v-b} = 2` (past terms guarded, future terms
self-guarding). Here `y` is `indA E 1` and `x` is `indB E b`. -/
theorem row1_sweep_eq {b : ℕ} (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph 1 b n).edgeFinset) :
    ∀ v < n, (if 1 ≤ v then indA E 1 (v - 1) else 0) + indA E 1 v + indB E b v +
      (if b ≤ v then indB E b (v - b) else 0) = 2 := by
  intro v hv
  by_cases hb1 : b ≤ 1
  · exact (row1_degenerate_contra hb1 hdeg hsub (by omega)).elim
  · have h := sweep_four (p := 1) (q := b) (by omega) (by omega) (by omega) hdeg hsub v hv
    omega


/-- `muVar` upper interface: two distinct tours at size `n` give `muVar a b ≤ ↑n`.
Proved now: `↑n` lies in the defining set, and `sInf` is a lower bound of the set
(`WithTop.isGLB_sInf`). -/
theorem muVar_le_of_two_tours {a b n : ℕ} {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph a b n) E₁) (h₂ : IsTour (piGraph a b n) E₂) (hne : E₁ ≠ E₂) :
    muVar a b ≤ (n : WithTop ℕ) := by
  have hmem : (n : WithTop ℕ) ∈ {x : WithTop ℕ | ∃ m : ℕ, x = m ∧
      ∃ F₁ F₂ : Finset (Sym2 (Fin m)), IsTour (piGraph a b m) F₁ ∧
        IsTour (piGraph a b m) F₂ ∧ F₁ ≠ F₂} := ⟨n, rfl, E₁, E₂, h₁, h₂, hne⟩
  exact sInf_le hmem

/-- `muVar` lower interface: if every `m < n` admits at most one tour, then
`↑n ≤ muVar a b`. Proved now via `IsGLB`: every member of the defining set is
`↑m` with `n ≤ m` (if `m < n` the two distinct tours would contradict uniqueness). -/
theorem le_muVar_of_unique_below {a b n : ℕ}
    (huniq : ∀ m < n, ∀ E₁ E₂ : Finset (Sym2 (Fin m)),
      IsTour (piGraph a b m) E₁ → IsTour (piGraph a b m) E₂ → E₁ = E₂) :
    (n : WithTop ℕ) ≤ muVar a b := by
  apply le_sInf
  rintro _ ⟨m, rfl, E₁, E₂, h₁, h₂, hne⟩
  by_cases hm : m < n
  · exact absurd (huniq m hm E₁ E₂ h₁ h₂) hne
  · exact_mod_cast Nat.le_of_not_lt hm

/-- `muVar = ⊤` interface: if no size admits two distinct tours, `muVar a b = ⊤`.
Proved now: the defining set is empty, and `sInf ∅ = ⊤` on `WithTop ℕ`. -/
theorem muVar_eq_top_of_unique_all {a b : ℕ}
    (huniq : ∀ m : ℕ, ∀ E₁ E₂ : Finset (Sym2 (Fin m)),
      IsTour (piGraph a b m) E₁ → IsTour (piGraph a b m) E₂ → E₁ = E₂) :
    muVar a b = ⊤ := by
  apply le_antisymm le_top
  apply le_sInf
  rintro _ ⟨m, _, E₁, E₂, h₁, h₂, hne⟩
  exact absurd (huniq m E₁ E₂ h₁ h₂) hne

end Leaper
